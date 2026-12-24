import Lean.Meta.Match.MatcherInfo
import Lean.Meta.Instances
import Lean.Structure
import Lean.ProjFns
import Lean.DeclarationRange
import LeanAudit.Common

/-!
# Twins: one meaning written several times

A fingerprint database per environment (`scan`) and a report over several
databases (`Report`). Fingerprints are computed on kernel terms of imported
artifacts, never on source text.

* `shape`: a structural hash. Binder names, universe levels and metadata are
  ignored (de Bruijn terms make alpha-equivalence free). A reference to a
  project constant is replaced by that constant's own shape one round earlier,
  so two families of definitions that are isomorphic through their helpers
  hash alike after `rounds` unfoldings. Theorems are proof-irrelevant: any
  reference to one, applied or not, hashes as a single tag. An inductive hashes
  as the sorted multiset of its constructor types, with itself as `SELF`.
* `minhash`: a MinHash signature of the set of subterm hashes, for near twins.
* `lits`: numeric literals of at least 16 that are not powers of two. Shared
  rare literals (opcode tables, round constants, moduli) tie two
  specifications of the same thing together across representations.
* `splits`: every `match` on an inductive with at least four constructors,
  with the operation classes used in each arm. Many functions splitting the
  same type is the same per-constructor meaning restated.
-/

open Lean

namespace LeanAudit.Twins

def coreRoots : List Name :=
  [`Init, `Lean, `Std, `Lake, `Mathlib, `Batteries, `Aesop, `Qq, `Plausible,
   `ProofWidgets, `ImportGraph, `LeanSearchClient]

def coreModule (m : Name) : Bool := coreRoots.contains m.getRoot

def moduleOf (env : Environment) (n : Name) : Option Name :=
  (env.getModuleIdxFor? n).map fun i => env.header.moduleNames[i.toNat]!

private def auxSuffixes : List String :=
  ["rec", "recOn", "casesOn", "noConfusion", "noConfusionType", "below", "brecOn",
   "binductionOn", "ibelow", "ctorIdx", "toCtorIdx", "sizeOf_spec", "injEq", "inj",
   "eq_def", "eq_unfold", "induct", "mutual_induct", "fun_cases", "ext_iff", "ctorElim",
   "ctorElimType", "elim", "noConfusionInfo", "induct_unfolding", "partial_correctness",
   "fixpoint_induct", "ofNat_toCtorIdx", "toCtorIdx_ofNat", "congr_simp", "hcongr"]

/-- A component like `instReprFoo` names a (usually derived) instance's helpers. -/
def derivedInstance : Name → Bool
  | .str p s => (s.startsWith "inst" && ((s.drop 4).toString.front.isUpper)) || derivedInstance p
  | .num p _ => derivedInstance p
  | .anonymous => false

/-- Generated or auxiliary names: hashed when referenced, never reported. -/
def hidden (env : Environment) (n : Name) : Bool :=
  n.isInternalDetail || derivedInstance n || isAuxRecursor env n || isNoConfusion env n ||
    Meta.isMatcherCore env n || env.isProjectionFn n ||
    match n with
    | .str _ s => auxSuffixes.contains s || s.startsWith "_" || s.startsWith "congr_eq_" || (s.startsWith "eq_" && (s.drop 3).toString.toNat?.isSome)
    | _ => true

def kindOf (env : Environment) (n : Name) : ConstantInfo → Option String
  | .thmInfo _ => some "theorem"
  | .defnInfo d =>
    if Meta.isInstanceCore env n then some "instance"
    else if let .sort u := d.type.getForallBody then some (if u.isZero then "pred" else "type")
    else if getReducibilityStatusCore env n == .reducible then some "abbrev"
    else some "def"
  | .inductInfo _ =>
    if isClass env n then some "class"
    else if isStructure env n then some "structure" else some "inductive"
  | .opaqueInfo _ => some "opaque"
  | .axiomInfo _ => some "axiom"
  | _ => none

/-! ## Operation classes -/

/-- Split a name component at underscores, digits and camel-case humps. -/
def tokens (s : String) : List String := Id.run do
  let mut out : Array String := #[]
  let mut cur : String := ""
  let mut prev : Char := ' '
  for c in s.toList do
    if !c.isAlphanum then
      if !cur.isEmpty then out := out.push cur.toLower
      cur := ""
    else
      let boundary := (c.isUpper && prev.isLower) || (c.isDigit != prev.isDigit && prev.isAlphanum)
      if boundary && !cur.isEmpty then
        out := out.push cur.toLower
        cur := ""
      cur := cur.push c
    prev := c
  if !cur.isEmpty then out := out.push cur.toLower
  return out.toList

private def classTable : List (Name × String) :=
  [(`HAdd.hAdd, "add"), (`Add.add, "add"), (`HSub.hSub, "sub"), (`Sub.sub, "sub"),
   (`HMul.hMul, "mul"), (`Mul.mul, "mul"), (`HDiv.hDiv, "div"), (`Div.div, "div"),
   (`HMod.hMod, "mod"), (`Mod.mod, "mod"), (`HAnd.hAnd, "and"), (`AndOp.and, "and"),
   (`HOr.hOr, "or"), (`OrOp.or, "or"), (`HXor.hXor, "xor"), (`Xor.xor, "xor"),
   (`HShiftLeft.hShiftLeft, "shl"), (`ShiftLeft.shiftLeft, "shl"),
   (`HShiftRight.hShiftRight, "shr"), (`ShiftRight.shiftRight, "shr"),
   (`Complement.complement, "not"), (`Neg.neg, "neg"), (`HPow.hPow, "pow"),
   (`BitVec.sshiftRight, "sar"), (`BitVec.sshiftRight', "sar"), (`BitVec.sdiv, "sdiv"),
   (`BitVec.smod, "smod"), (`BitVec.srem, "smod"), (`BitVec.umod, "mod"), (`BitVec.udiv, "div"),
   (`BitVec.slt, "scmp"), (`BitVec.sle, "scmp"), (`BitVec.ult, "cmp"), (`BitVec.ule, "cmp"),
   (`LT.lt, "cmp"), (`LE.le, "cmp"), (`GT.gt, "cmp"), (`GE.ge, "cmp"),
   (`BitVec.signExtend, "sext"), (`BitVec.zeroExtend, "zext"), (`BitVec.setWidth, "zext"),
   (`BitVec.rotateLeft, "rotl"), (`BitVec.rotateRight, "rotr"), (`BitVec.extractLsb', "extract"),
   (`BitVec.extractLsb, "extract"), (`BitVec.append, "concat"), (`HAppend.hAppend, "concat")]

/-- Tokens that name an operation wherever they occur in a project name. -/
private def strong : List (String × String) :=
  [("add", "add"), ("sub", "sub"), ("mul", "mul"), ("div", "div"), ("mod", "mod"),
   ("rem", "mod"), ("urem", "mod"), ("umod", "mod"), ("udiv", "div"), ("xor", "xor"),
   ("shl", "shl"), ("lsh", "shl"), ("sll", "shl"), ("shr", "shr"), ("rsh", "shr"),
   ("srl", "shr"), ("lshr", "shr"), ("sar", "sar"), ("arsh", "sar"), ("sra", "sar"),
   ("ashr", "sar"), ("sdiv", "sdiv"), ("smod", "smod"), ("srem", "smod"), ("slt", "scmp"),
   ("sgt", "scmp"), ("sext", "sext"), ("signextend", "sext"), ("zext", "zext"),
   ("rotl", "rotl"), ("rotr", "rotr"), ("mulh", "mulh"), ("mulhu", "mulh"), ("mulhsu", "mulh"),
   ("exp", "pow"), ("pow", "pow")]

/-- Tokens too common elsewhere to count unless they start the name. -/
private def weak : List (String × String) :=
  [("and", "and"), ("or", "or"), ("not", "not"), ("neg", "neg"), ("lt", "cmp"),
   ("gt", "cmp"), ("eq", "eq"), ("iszero", "eq"), ("byte", "byte")]

private def generic : List (String × String) :=
  [("add", "add"), ("sub", "sub"), ("mul", "mul"), ("div", "div"), ("mod", "mod"),
   ("neg", "neg"), ("and", "and"), ("or", "or"), ("xor", "xor"), ("not", "not"),
   ("land", "and"), ("lor", "or"), ("lnot", "not"), ("shiftLeft", "shl"),
   ("shiftRight", "shr"), ("ushiftRight", "shr")]

def opClass (core : Bool) (n : Name) : Option String := Id.run do
  if let some (_, c) := classTable.find? (·.1 == n) then return some c
  let .str _ s := n | return none
  if core then return (generic.find? (·.1 == s)).map (·.2)
  let ts := tokens s
  for t in ts do
    if let some (_, c) := strong.find? (·.1 == t) then return some c
  if let t :: _ := ts then
    if let some (_, c) := weak.find? (·.1 == t) then return some c
  return none

/-! ## Structural hashing -/

structure Ctx where
  env : Environment
  internal : Name → Bool
  rounds : Nat := 3
  exactNames : Bool := false

structure Cache where
  names : Std.HashMap (Name × Nat) UInt64 := {}
  deriving Inhabited

abbrev M := StateM Cache

structure Local where
  memo : Std.HashMap Expr (UInt64 × Nat) := {}
  bag : Std.HashSet UInt64 := {}
  lits : Std.HashSet Nat := {}
  collect : Bool := false
  dag : Nat := 0
  deriving Inhabited

private def mix (k : UInt64) (hs : List UInt64) : UInt64 := hs.foldl mixHash k

private def isTheorem (env : Environment) (c : Name) : Bool :=
  match env.find? c with
  | some (.thmInfo _) => true
  | _ => false

private def kindTag : ConstantInfo → UInt64
  | .defnInfo _ => 60 | .thmInfo _ => 61 | .inductInfo _ => 62 | .ctorInfo _ => 63
  | .recInfo _ => 64 | .opaqueInfo _ => 65 | .axiomInfo _ => 66 | .quotInfo _ => 67

private def interesting (n : Nat) : Bool := n >= 16 && n &&& (n - 1) != 0

mutual
/-- The shape of constant `c` after `r` rounds. Round zero sees only its kind and arity. -/
partial def nameHash (ctx : Ctx) (c : Name) (r : Nat) : M UInt64 := do
  if let some h := (← get).names[(c, r)]? then return h
  let some ci := ctx.env.find? c | return mixHash 6 (hash c)
  let h ← if r == 0 then pure (mix (kindTag ci) [ci.type.getForallArity.toUInt64]) else
    match ci with
    | .defnInfo d => do
      let (v, _) ← (exprHash ctx c (r-1) 0 d.value).run' {}
      pure (mixHash 40 v)
    | .opaqueInfo d => do
      let (v, _) ← (exprHash ctx c (r-1) 0 d.type).run' {}
      pure (mixHash 41 v)
    | .thmInfo _ => pure 21
    | .inductInfo i => inductHash ctx c (r-1) i
    | .ctorInfo k => do pure (mix 30 [← nameHash ctx k.induct r, k.cidx.toUInt64])
    | .recInfo k => do pure (mix 31 [← nameHash ctx k.getMajorInduct r])
    | _ => pure (mixHash 6 (hash c))
  modify fun s => { s with names := s.names.insert (c, r) h }
  return h

partial def inductHash (ctx : Ctx) (c : Name) (r : Nat) (i : InductiveVal) : M UInt64 := do
  let mut hs : Array UInt64 := #[]
  for k in i.ctors do
    let some (.ctorInfo kv) := ctx.env.find? k | continue
    let ((h, _), _) ← (exprHash ctx c r 0 kv.type).run {}
    hs := hs.push h
  return (hs.qsort (· < ·)).foldl mixHash (mix 50 [i.numParams.toUInt64, i.numIndices.toUInt64])

partial def constHash (ctx : Ctx) (self : Name) (r : Nat) (c : Name) : M UInt64 := do
  if ctx.exactNames then return mixHash 6 (hash c)
  if c == self then return 4
  if isTheorem ctx.env c then return 21
  if !ctx.internal c then return mixHash 6 (hash c)
  nameHash ctx c r

/-- Hash and capped tree size, memoized on the term. -/
partial def exprHash (ctx : Ctx) (self : Name) (r : Nat) (depth : Nat) (e : Expr) :
    StateT Local M (UInt64 × Nat) := do
  if let some v := (← get).memo[e]? then return v
  if !ctx.exactNames && depth > 4000 then return (99, 1)
  let v ← match e with
    | .bvar i => pure (mixHash 1 i.toUInt64, 1)
    | .fvar _ | .mvar _ => pure (2, 1)
    | .sort u => pure (if ctx.exactNames then mixHash 3 (hash u) else 3, 1)
    | .const c us => do
      let h ← constHash ctx self r c
      pure (if ctx.exactNames then mixHash h (hash us) else h, 1)
    | .app f a =>
      let thm := match e.getAppFn with
        | .const c _ => isTheorem ctx.env c
        | _ => false
      if thm && !ctx.exactNames then pure (21, 1) else do
        let (hf, sf) ← exprHash ctx self r (depth+1) f
        let (ha, sa) ← exprHash ctx self r (depth+1) a
        pure (mix 7 [hf, ha], min 100000 (sf + sa + 1))
    | .lam _ t b _ | .forallE _ t b _ => do
      let k : UInt64 := if e.isLambda then 8 else 9
      let (ht, st) ← exprHash ctx self r (depth+1) t
      let (hb, sb) ← exprHash ctx self r (depth+1) b
      pure (mix k [ht, hb], min 100000 (st + sb + 1))
    | .letE _ t v b _ => do
      let (ht, st) ← exprHash ctx self r (depth+1) t
      let (hv, sv) ← exprHash ctx self r (depth+1) v
      let (hb, sb) ← exprHash ctx self r (depth+1) b
      pure (mix 10 [ht, hv, hb], min 100000 (st + sv + sb + 1))
    | .lit (.natVal n) => do
      if (← get).collect && interesting n then
        modify fun s => { s with lits := s.lits.insert n }
      pure (mixHash 11 (hash n), 1)
    | .lit (.strVal s) => pure (mixHash 12 (hash s), 1)
    | .mdata _ b => exprHash ctx self r depth b
    | .proj s i b => do
      let hs ← constHash ctx self r s
      let (hb, sb) ← exprHash ctx self r (depth+1) b
      pure (mix 13 [hs, i.toUInt64, hb], sb + 1)
  modify fun s =>
    let bag := if s.collect && v.2 >= 4 then s.bag.insert v.1 else s.bag
    { s with memo := s.memo.insert e v, bag, dag := s.dag + 1 }
  return v
end

/-- Statement mode retains universe levels, named references and proof
arguments. Twin discovery continues to erase them for similarity. -/
def statementHash (env : Environment) (params : List Name) (e : Expr) : UInt64 :=
  let ls := (List.range params.length).map fun i => Level.param (.num .anonymous i)
  let e := e.instantiateLevelParams params ls
  let ctx : Ctx := {env, internal := fun _ => false, exactNames := true}
  (((exprHash ctx .anonymous 0 0 e).run' {}).run' {}).1

def minhashWidth : Nat := 32

def minhash (bag : Std.HashSet UInt64) : Array UInt64 := Id.run do
  let mut sig := Array.replicate minhashWidth (UInt64.ofNat (2^64 - 1))
  for h in bag do
    for k in [:minhashWidth] do
      let v := mixHash h (0x9e3779b97f4a7c15 * (k.toUInt64 + 1))
      if v < sig[k]! then sig := sig.set! k v
  return sig

/-! ## Case splits -/

structure Arm where
  ctor : String
  ops : Array String
  deriving Inhabited, ToJson, FromJson

structure Split where
  ind : Name
  ctors : Nat
  arms : Array Arm
  deriving Inhabited, ToJson, FromJson

private def opsOf (env : Environment) (e : Expr) : Array String :=
  let cs := e.getUsedConstants
  let out := cs.foldl (init := (#[] : Array String)) fun acc c =>
    let core := (moduleOf env c).all coreModule
    match opClass core c with
    | some k => if acc.contains k then acc else acc.push k
    | none => acc
  out.qsort (· < ·)

/-- Peel `n` leading binders of a pi type, returning their domains and the rest. -/
private def peel (t : Expr) : Nat → Array Expr → Array Expr × Expr
  | 0, acc => (acc, t)
  | n+1, acc => match t with
    | .forallE _ d b _ => peel b n (acc.push d)
    | _ => (acc, t)

private def splitOf (env : Environment) (m : Name) (args : Array Expr) : Option Split := do
  let info ← Meta.getMatcherInfoCore? env m
  let some ci := env.find? m | none
  let alts := info.numAlts
  let base := info.numParams + 1 + info.numDiscrs
  guard (args.size >= base + alts)
  let (doms, _) := peel ci.type (base + alts) #[]
  guard (doms.size == base + alts)
  -- The first discriminant whose type is an inductive with at least four constructors.
  let mut pick : Option (Nat × InductiveVal) := none
  for d in [:info.numDiscrs] do
    let some (.inductInfo iv) := (doms[info.numParams + 1 + d]!.getAppFn.constName?).bind env.find? | continue
    if iv.ctors.length >= 4 then pick := some (d, iv); break
  let (d, iv) ← pick
  let mut arms : Array Arm := #[]
  for k in [:alts] do
    let mut altTy := doms[base + k]!
    while altTy.isForall do altTy := altTy.bindingBody!
    let pats := altTy.getAppArgs
    let ctor := match pats[d]? >>= (·.getAppFn.constName?) with
      | some c => if iv.ctors.contains c then (match c with | .str _ s => s | _ => "_") else "_"
      | none => "_"
    let ops := opsOf env args[base + k]!
    match arms.findIdx? (·.ctor == ctor) with
    | some j => arms := arms.modify j fun a =>
        { a with ops := ops.foldl (fun s o => if s.contains o then s else s.push o) a.ops }
    | none => arms := arms.push ⟨ctor, ops⟩
  let covered := (arms.filter (·.ctor != "_")).size
  guard (covered >= 4)
  return ⟨iv.name, iv.ctors.length, arms⟩

/-- Every matcher application in a term, visiting shared subterms once. -/
partial def splits (env : Environment) (e : Expr) : Array Split := Id.run do
  let mut seen : Std.HashSet Expr := {}
  let mut todo := [e]
  let mut out := #[]
  let mut steps := 0
  while let x :: rest := todo do
    todo := rest
    steps := steps + 1
    if steps > 200000 then break
    if seen.contains x then continue
    seen := seen.insert x
    match x with
    | .app .. =>
      let fn := x.getAppFn
      let args := x.getAppArgs
      if let .const m _ := fn then
        if let some s := splitOf env m args then out := out.push s
      todo := args.toList ++ (if fn.isApp then [] else [fn]) ++ todo
    | .lam _ t b _ | .forallE _ t b _ => todo := t :: b :: todo
    | .letE _ t v b _ => todo := t :: v :: b :: todo
    | .mdata _ b | .proj _ _ b => todo := b :: todo
    | _ => pure ()
  return out

/-! ## Database -/

structure Entry where
  name : Name
  module : Name
  kind : String
  line : Nat := 0
  lines : Nat := 0
  size : Nat := 0
  shape : UInt64 := 0
  type : UInt64 := 0
  minhash : Array UInt64 := #[]
  lits : Array Nat := #[]
  splits : Array Split := #[]
  ctorNames : Array String := #[]
  deriving Inhabited, ToJson, FromJson

structure Db where
  leanVersion : String := Lean.versionString
  modules : Array Name := #[]
  /-- Modules that could not be imported with the rest (missing artifacts, clashes). -/
  skipped : Array Name := #[]
  /-- Artifacts left behind by moved or deleted sources, never scanned. -/
  orphans : Array Name := #[]
  entries : Array Entry := #[]
  deriving Inhabited, ToJson, FromJson

private def ranges (env : Environment) (n : Name) : Nat × Nat :=
  match declRangeExt.find? (level := .exported) env n <|> declRangeExt.find? (level := .server) env n with
  | some r => (r.range.pos.line, r.range.endPos.line + 1 - r.range.pos.line)
  | none => (0, 0)

private def collectExpr (ctx : Ctx) (self : Name) (r : Nat) (es : List Expr) (s : Local) :
    M (Array UInt64 × Local) := do
  let mut st := { s with collect := true }
  let mut hs := #[]
  for e in es do
    let ((h, _), st') ← (exprHash ctx self r 0 e).run st
    st := { st' with memo := {} , dag := st'.dag }
    hs := hs.push h
  return (hs, st)

/-- Fingerprint one reported constant. -/
def entry (ctx : Ctx) (n : Name) (m : Name) (kind : String) (ci : ConstantInfo) : M Entry := do
  let r := ctx.rounds
  let (line, lines) := ranges ctx.env n
  let ((ty, _), _) ← (exprHash ctx n (r-1) 0 ci.type).run {}
  let mut e : Entry := { name := n, module := m, kind, line, lines, type := ty }
  match ci with
  | .defnInfo d =>
    let (hs, st) ← collectExpr ctx n (r-1) [d.value] {}
    e := { e with shape := mixHash 40 hs[0]!, size := st.dag, splits := splits ctx.env d.value,
                  lits := st.lits.toArray.qsort (· < ·) |>.extract 0 128,
                  minhash := if st.bag.size >= 8 then minhash st.bag else #[] }
  | .thmInfo t =>
    let (_, st) ← collectExpr ctx n (r-1) [t.type] {}
    e := { e with shape := ty, size := st.dag,
                  minhash := if st.bag.size >= 8 then minhash st.bag else #[] }
  | .inductInfo iv =>
    let shape ← nameHash ctx n r
    let ctors := iv.ctors.filterMap fun k => ctx.env.find? k
    let (_, st) ← collectExpr ctx n (r-1) (ctors.map (·.type)) {}
    e := { e with shape, size := st.dag, lits := st.lits.toArray.qsort (· < ·) |>.extract 0 128,
                  ctorNames := iv.ctors.toArray.map fun k => match k with | .str _ s => s | _ => "_",
                  minhash := if st.bag.size >= 8 then minhash st.bag else #[] }
  | _ => e := { e with shape := ty }
  return e

/-- Scan the constants of every selected non-core module. Imported helpers
outside the selection still contribute their shapes through references. -/
def scan (env : Environment) (select : Name → Bool) (rounds := 3) : Db := Id.run do
  let internal := fun c => (moduleOf env c).any (!coreModule ·)
  let ctx : Ctx := { env, internal, rounds }
  let mut cache : Cache := {}
  let mut db : Db := {}
  for i in [:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]!
    if coreModule m then continue
    if !select m then continue
    db := { db with modules := db.modules.push m }
    for n in env.header.moduleData[i]!.constNames do
      if hidden env n then continue
      let some ci := env.find? n | continue
      let some kind := kindOf env n ci | continue
      if kind == "instance" then continue
      let (e, c) := (entry ctx n m kind ci).run cache
      -- Keep round hashes across constants; local memos were already dropped.
      cache := c
      db := { db with entries := db.entries.push e }
  return db

end LeanAudit.Twins
