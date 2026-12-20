import LeanAudit.Probe

/-!
Bounded inversion of preconditions and of paths on which two applications differ.
All constraints are search hints. An omitted atom, a wrapping addition, or an
unlawful BEq instance can make a row useless. Only the caller can certify a row.
-/
open Lean Meta

namespace LeanAudit.ConstrainGen

structure Config where
  maxBranches : Nat := 48
  maxBuffer : Nat := 2048
  unfoldDepth : Nat := 5
  recordDepth : Nat := 8

structure Mutation where
  original : Name
  mutant : Name

private def head (e : Expr) := e.getAppFn.constName?.getD .anonymous
private def buffer (n : Name) := [`ByteArray, `Array, `List].contains n
private def numeric (n : Name) :=
  [`Nat, `Int, `UInt8, `UInt16, `UInt32, `UInt64, `Int8, `Int16, `Int32, `Int64, `BitVec].contains n

private structure Frame where
  fields : Array Expr := #[]
  premises : Array Expr := #[]
  args : Array Expr := #[]

/-- Open constructor fields in dependency order. Keep collections and machine
numbers intact so the solver can reason about their public operations. -/
private partial def withFields (t : Expr) (f : Frame) (depth : Nat)
    (k : Frame → Expr → MetaM (Option String)) : MetaM (Option String) := do
  let t ← whnfD t
  let n := head t
  let proof ← isProp t
  if !proof && depth > 0 && !numeric n && !buffer n && n != `String && n != `Fin then
    if let some (.inductInfo i) := (← getEnv).find? n then
      if let [ctor] := i.ctors then
        if i.numIndices == 0 && t.getAppNumArgs == i.numParams then
          let c := mkAppN (mkConst ctor t.getAppFn.constLevels!) t.getAppArgs
          let rec loop (c ty : Expr) (f : Frame) (left : Nat) : MetaM (Option String) := do
            match left with
            | 0 => k f c
            | m+1 =>
              withFields ty.bindingDomain! f (depth-1) fun f x =>
                loop (mkApp c x) (ty.bindingBody!.instantiate1 x) f m
          let ty ← inferType c
          return ← loop c ty f ty.getForallArity
  withLocalDeclD `field t fun x =>
    k {f with fields := f.fields.push x, premises := if proof then f.premises.push t else f.premises} x

private partial def openType (t : Expr) (depth : Nat) (f : Frame)
    (k : Frame → Expr → MetaM (Option String)) : MetaM (Option String) := do
  unless t.isForall do return ← k f t
  let dom := t.bindingDomain!
  if ← isProp dom then
    withLocalDeclD `pre dom fun h =>
      openType (t.bindingBody!.instantiate1 h) depth {f with premises := f.premises.push dom} k
  else
    withFields dom f depth fun f v =>
      openType (t.bindingBody!.instantiate1 v) depth {f with args := f.args.push v} k

/-- Head reduction only. In particular, do not reduce comparisons to recursors. -/
private partial def expose (env : Environment) (e : Expr) (fuel := 32) : Expr := Id.run do
  if fuel == 0 then return e
  let e := e.consumeMData.headBeta
  if let .letE _ _ v b _ := e then return expose env (b.instantiate1 v) (fuel-1)
  if let .proj s i x := e then
    if let some (.inductInfo d) := env.find? s then
      let x := expose env x (fuel-1)
      if d.ctors.contains (head x) then
        if let some v := x.getAppArgs[d.numParams+i]? then return expose env v (fuel-1)
  -- Matchers for a one-constructor type elaborate to a casesOn application.
  if let .str ind "casesOn" := head e then
    if let some (.inductInfo d) := env.find? ind then
      let a := e.getAppArgs
      if d.ctors.length == 1 && d.numIndices == 0 && a.size >= d.numParams+3 then
        let x := expose env a[d.numParams+1]! (fuel-1)
        if x.isAppOf d.ctors.head! then
          let args := x.getAppArgs.extract d.numParams x.getAppNumArgs ++ a.extract (d.numParams+3) a.size
          return expose env (a[d.numParams+2]!.beta args) (fuel-1)
  if let some p := env.getProjectionFnInfo? (head e) then
    let a := e.getAppArgs
    if let some x := a[p.numParams]? then
      let x := expose env x (fuel-1)
      if x.isAppOf p.ctorName then
        if let some v := x.getAppArgs[p.numParams+p.i]? then
          return expose env (mkAppN v (a.extract (p.numParams+1) a.size)) (fuel-1)
  return e

private def delta? (env : Environment) (e : Expr) : Option Expr := do
  let .const n us := e.getAppFn | none
  guard (Probe.project env n && !env.isProjectionFn n && !recExt.isTagged env n)
  let some (.defnInfo d) := env.find? n | none
  guard (e.getAppNumArgs >= d.value.getNumHeadLambdas)
  return (d.value.instantiateLevelParams d.levelParams us).beta e.getAppArgs

private inductive Rel where
  | eq | ne | le | lt
  deriving BEq, Inhabited

private structure Atom where
  rel : Rel
  l : Expr
  r : Expr
  deriving BEq, Inhabited

private abbrev Paths := Array (Array Atom)
private def anyPath : Paths := #[#[]]

private def cross (limit : Nat) (ps qs : Paths) : Paths := Id.run do
  let mut out := #[]
  for p in ps do
    for q in qs do
      if out.size >= limit then return out
      out := out.push (p ++ q)
  return out

private def branch? (e : Expr) : Option (Expr × Expr × Expr) := do
  let a := e.getAppArgs
  if e.isAppOfArity `cond 4 || e.isAppOfArity `ite 5 then
    return (a[1]!, a[a.size-2]!, a.back!)
  guard (e.isAppOfArity `dite 5)
  let arm := fun x => (x : Expr).bindingBody!.lowerLooseBVars 1 1
  guard (a[3]!.isLambda && a[4]!.isLambda &&
    !a[3]!.bindingBody!.hasLooseBVar 0 && !a[4]!.bindingBody!.hasLooseBVar 0)
  return (a[1]!, arm a[3]!, arm a[4]!)

private def truth? (e : Expr) : Option Bool :=
  if e.isConstOf `Bool.true || e.isConstOf `True then some true
  else if e.isConstOf `Bool.false || e.isConstOf `False then some false else none

private structure Search where
  env : Environment
  cfg : Config

/-- Invert a Boolean or a proposition at either polarity. Alternatives are
bounded during construction, before distributing conjunction over disjunction. -/
private partial def paths (s : Search) (e : Expr) (want : Bool) (depth : Nat) : Paths := Id.run do
  let e := expose s.env e
  let n := head e
  let a := e.getAppArgs
  let cap := s.cfg.maxBranches
  let both := cross cap
  let either := fun (p q : Paths) => (p ++ q).extract 0 cap
  if let some b := truth? e then return if b == want then anyPath else #[]
  if [`Not, `Bool.not].contains n && a.size == 1 then return paths s a[0]! (!want) depth
  if n == `Decidable.decide && a.size == 2 then return paths s a[0]! want depth
  if [`And, `Bool.and, `Or, `Bool.or].contains n && a.size == 2 then
    let p := paths s a[0]! want depth
    let q := paths s a[1]! want depth
    return if want == (n == `And || n == `Bool.and) then both p q else either p q
  if let some (c,t,u) := branch? e then
    return either (both (paths s c true depth) (paths s t want depth))
      (both (paths s c false depth) (paths s u want depth))
  if [`Eq,`Ne,`BEq.beq,`bne,`Iff,`LT.lt,`LE.le].contains n && a.size >= 2 then
    let l := expose s.env a[a.size-2]!
    let r := expose s.env a.back!
    let eq := want != (n == `Ne || n == `bne)
    if n == `LT.lt || n == `LE.le then
      let rel := if want == (n == `LT.lt) then Rel.lt else Rel.le
      return #[#[if want then ⟨rel,l,r⟩ else ⟨rel,r,l⟩]]
    if let some b := truth? r then return paths s l (eq == b) depth
    if let some b := truth? l then return paths s r (eq == b) depth
    if n == `Iff || (a[0]!.isConstOf `Bool && !(l.isFVar && r.isFVar)) then
      return either (both (paths s l true depth) (paths s r eq depth))
        (both (paths s l false depth) (paths s r (!eq) depth))
    for (x,y) in [(l,r),(r,l)] do
      if let some (c,t,u) := branch? x then
        let sub := fun v => paths s (mkApp3 (mkConst `Eq [.one]) a[0]! v y) eq depth
        return either (both (paths s c true depth) (sub t)) (both (paths s c false depth) (sub u))
    return #[#[⟨if eq then .eq else .ne,l,r⟩]]
  if depth > 0 then
    if let some b := delta? s.env e then return paths s b want (depth-1)
  return #[#[⟨.eq,e,toExpr want⟩]]

/-- Follow the changed argument under shared conditions. A dropped conjunction
can only change a result if the retained operand holds and the other fails. -/
private partial def difference (s : Search) (old new : Expr) (fuel := 24) : MetaM Paths := do
  let old := expose s.env old
  let new := expose s.env new
  if old == new || fuel == 0 then return #[]
  let assume := fun x b => paths s x b s.cfg.unfoldDepth
  let both := cross s.cfg.maxBranches
  if let some (c,t,u) := branch? old then
    if let some (c',t',u') := branch? new then
      if c == c' then
        let left ← if t == t' then pure #[] else difference s t t' (fuel-1)
        let right ← if u == u' then pure #[] else difference s u u' (fuel-1)
        return both (assume c true) left ++ both (assume c false) right
      if t == t' && u == u' then return ← difference s c c' (fuel-1)
    if new == t || new == u then
      return both (assume c (new == u)) (← difference s t u (fuel-1))
  if old.isAppOfArity `Bool.and 2 || old.isAppOfArity `Bool.or 2 then
    let b := old.isAppOf `Bool.and
    let a := old.getAppArgs
    for i in [:2] do
      if new == a[i]! then return both (assume a[i]! b) (assume a[1-i]! (!b))
      if new.getAppFn == old.getAppFn && new.getAppNumArgs == 2 && new.getAppArgs[i]! == a[i]! then
        return both (assume a[i]! b) (← difference s a[1-i]! new.getAppArgs[1-i]! (fuel-1))
  let ty ← inferType old
  if ty.isConstOf `Bool || ty.isProp then
    return both (assume old false) (assume new true) ++ both (assume old true) (assume new false)
  if old.getAppFn == new.getAppFn && old.getAppNumArgs == new.getAppNumArgs then
    for x in old.getAppArgs, y in new.getAppArgs do
      if x != y then return ← difference s x y (fuel-1)
  return #[#[⟨.ne,old,new⟩]]

private def guidance (s : Search) (f : Frame) (post : Expr) (m : Mutation) : MetaM Paths := do
  let some (.defnInfo orig) := s.env.find? m.original | return #[]
  let some (.defnInfo changed) := s.env.find? m.mutant | return #[]
  let mut out := #[]
  for e in f.premises.push post do
    let some call := e.find? (fun x => x.isAppOf m.mutant && !x.hasLooseBVars &&
      x.getAppNumArgs >= changed.value.getNumHeadLambdas) | continue
    let apply := fun (d : DefinitionVal) =>
      (d.value.instantiateLevelParams d.levelParams call.getAppFn.constLevels!).beta call.getAppArgs
    out := out ++ (← difference s (apply orig) (apply changed))
  return out.extract 0 s.cfg.maxBranches

private inductive Key where
  | field (x : Expr)
  | size (x : Expr)
  | elem (x : Expr) (i : Nat)
  deriving BEq, Hashable, Inhabited

private def elemType (ty : Expr) := if ty.isConstOf `ByteArray then mkConst `UInt8 else ty.appArg!

private def Key.type : Key → MetaM Expr
  | .field x => inferType x
  | .size _ => pure (mkConst `Nat)
  | .elem x _ => return elemType (← inferType x)

private partial def number? (e : Expr) : Option Int := do
  if let some n := getRawNatValue? e then return n
  if e.isAppOfArity `OfNat.ofNat 3 then return (← getRawNatValue? e.getAppArgs[1]!)
  if e.isAppOfArity `Neg.neg 3 then return -(← number? e.appArg!)
  if [`HAdd.hAdd,`HMul.hMul,`Nat.add,`Nat.mul].contains (head e) && e.getAppNumArgs >= 2 then
    let x ← number? e.appFn!.appArg!
    let y ← number? e.appArg!
    return if [`HAdd.hAdd,`Nat.add].contains (head e) then x+y else x*y
  none

private def base? (s : Search) (e : Expr) : Option Expr := do
  let e := expose s.env e
  let e := if [`ByteArray.data,`Array.toList].contains (head e) && e.isApp then
    expose s.env e.appArg! else e
  guard e.isFVar
  return e

private def key? (s : Search) (e : Expr) : Option Key := do
  let e := expose s.env e
  if e.isFVar then return .field e
  let n := head e
  if [`ByteArray.size, `Array.size, `List.length].contains n && e.isApp then
    return .size (← base? s e.appArg!)
  let checked := [`GetElem.getElem,`ByteArray.get,`Array.getInternal].contains n
  guard (checked || [`ByteArray.get!, `Array.get!, `List.get!, `GetElem?.getElem!,
    `GetElem?.getElem?, `List.get?, `Array.get?].contains n)
  let a := e.getAppArgs
  let endPos := a.size - (if checked then 1 else 0)
  guard (endPos >= 2)
  let i ← number? (expose s.env a[endPos-1]!)
  guard (0 ≤ i && i.toNat < s.cfg.maxBuffer)
  return .elem (← base? s a[endPos-2]!) i.toNat

private structure Term where
  keys : Array Key := #[]
  offset : Int := 0
  literal : Option Expr := none
  deriving Inhabited

private def var (x : Key) : Term := {keys := #[x]}
private def num (n : Int) : Term := {offset := n}

private structure Constraint where
  rel : Rel
  lhs : Term
  rhs : Term
  deriving Inhabited

private def cast (n : Name) : Bool :=
  [`UInt8.toUInt16, `UInt8.toUInt32, `UInt8.toUInt64, `UInt8.toNat, `UInt16.toNat,
   `UInt32.toNat, `UInt64.toNat, `BitVec.toNat, `UInt16.ofNat, `UInt32.ofNat, `UInt64.ofNat].contains n

private partial def term? (s : Search) (e : Expr) (fuel : Nat) : Option Term := do
  let e := expose s.env e
  if let some x := key? s e then return var x
  if let some n := number? e then return num n
  if !e.hasFVar && !e.hasLooseBVars then return {literal := some e}
  guard (fuel > 0)
  if cast (head e) && e.isApp then return ← term? s e.appArg! (fuel-1)
  if [`HAdd.hAdd,`Nat.add,`Add.add].contains (head e) && e.getAppNumArgs >= 2 then
    let l ← term? s e.appFn!.appArg! (fuel-1)
    let r ← term? s e.appArg! (fuel-1)
    guard (l.literal.isNone && r.literal.isNone)
    return {keys := l.keys ++ r.keys, offset := l.offset + r.offset}
  term? s (← delta? s.env e) (fuel-1)

/-- Invert byte loads by their shifts, independent of helper names and tree
association. A shift by 8*k reads bits [8*k, 8*k+8) of the desired word. -/
private partial def unpack (s : Search) (e : Expr) (value shift fuel : Nat) : Array Constraint := Id.run do
  if fuel == 0 || shift >= 64 then return #[]
  let e := expose s.env e
  if let some k@(.elem ..) := key? s e then
    return #[⟨.eq, var k, num ((value >>> shift) % 256)⟩]
  if cast (head e) && e.isApp then return unpack s e.appArg! value shift (fuel-1)
  if e.getAppNumArgs >= 2 then
    if [`HOr.hOr, `HAdd.hAdd].contains (head e) then
      return unpack s e.appFn!.appArg! value shift (fuel-1) ++ unpack s e.appArg! value shift (fuel-1)
    if e.isAppOf `HShiftLeft.hShiftLeft then
      if let some n := number? e.appArg! then
        return unpack s e.appFn!.appArg! value (shift + n.toNat) (fuel-1)
  if let some b := delta? s.env e then return unpack s b value shift (fuel-1)
  return #[]

private def slice? (s : Search) (e : Expr) : Option (Expr × Nat) := do
  let a := e.getAppArgs
  if [`ByteArray.extract,`Array.extract].contains (head e) && a.size >= 3 then
    return (← base? s a[a.size-3]!, (← number? a[a.size-2]!).toNat)
  if e.isAppOfArity `List.take 3 then
    let xs := expose s.env a[2]!
    if xs.isAppOfArity `List.drop 3 then
      return (← base? s xs.appArg!, (← number? xs.appFn!.appArg!).toNat)
    return (← base? s xs, 0)
  none

private def compileAtom (s : Search) (a : Atom) : MetaM (Array Constraint) := do
  let term := fun x => term? s x (s.cfg.unfoldDepth+3)
  for (l,r) in [(a.l,a.r),(a.r,a.l)] do
    if a.rel == .eq then
      if let some (x,start) := slice? s l then
        let r := if r.isAppOfArity `ByteArray.mk 1 then r.appArg! else r
        if let some vs := (← getArrayLit? r) <|> (← getListLit? r) then
          if start + vs.size > s.cfg.maxBuffer then return #[]
          let mut cs := #[]
          for v in vs, i in [:vs.size] do
            if let some t := term v then cs := cs.push ⟨.eq,var (.elem x (start+i)),t⟩
          return cs
      if let some n := number? r then
        if l.hasFVar && (key? s l).isNone then
          let cs := unpack s l n.toNat 0 (s.cfg.unfoldDepth+12)
          if !cs.isEmpty then return cs
    if a.rel == .eq || a.rel == .ne then
      if let some k@(.elem x i) := key? s l then
        if r.isAppOfArity `Option.some 2 then
          if let some t := term r.appArg! then return #[⟨a.rel, var k, t⟩]
        if r.isAppOfArity `Option.none 1 then
          return if a.rel == .eq then #[⟨.le,var (.size x),num i⟩] else #[⟨.lt,num i,var (.size x)⟩]
  let some l := term a.l | return #[]
  let some r := term a.r | return #[]
  if l.keys.isEmpty && r.keys.isEmpty then return #[]
  return #[⟨a.rel,l,r⟩]

private structure Domain where
  lo : Option Int := none
  hi : Option Int := none
  banned : List Int := []
  fixed : Option Expr := none
  avoid : List Expr := []
  deriving BEq, Inhabited

private abbrev Domains := Std.HashMap Key Domain

private def initial (k : Key) (maxSize : Nat) : MetaM Domain := do
  if let .size _ := k then return {lo := some 0, hi := some maxSize}
  let t ← k.type
  if t.isConstOf `Nat then return {lo := some 0}
  if let some m ← getLitValueModulus? t then
    if [`Int8,`Int16,`Int32,`Int64].contains (head t) then
      return {lo := some (-Int.ofNat (m/2)), hi := some (Int.ofNat (m/2)-1)}
    return {lo := some 0, hi := some (Int.ofNat m-1)}
  return {}

private def bound (d : Domains) (t : Term) (upper : Bool) : Option Int := do
  guard t.literal.isNone
  let mut r := t.offset
  for k in t.keys do
    let v := d.getD k {}
    r := r + (← if upper then v.hi else v.lo)
  return r

private def update (ds : Domains) (x y : Term) (rel : Rel) (upper : Bool) : Domains := Id.run do
  let mut ds := ds
  for k in x.keys, i in [:x.keys.size] do
    let mut d := ds.getD k {}
    if x.keys.size == 1 && x.offset == 0 && (rel == .eq || rel == .ne) then
      let lit := if y.keys.size == 1 && y.offset == 0 then (ds.getD y.keys[0]! {}).fixed else y.literal
      if let some e := lit then
        if rel == .eq && d.fixed.isNone then d := {d with fixed := some e}
        if rel == .ne && !d.avoid.contains e then d := {d with avoid := e :: d.avoid}
    let rest := {x with keys := x.keys.eraseIdx! i}
    if let some rhs := bound ds y upper then
      if let some others := bound ds rest (!upper) then
        let b := rhs - others
        if rel == .ne then
          if bound ds y (!upper) == some rhs && bound ds rest upper == some others && !d.banned.contains b then
            d := {d with banned := b :: d.banned}
        else if upper then
          let hi := b - (if rel == .lt then 1 else 0)
          d := {d with hi := some (min hi (d.hi.getD hi))}
        else
          let lo := b + (if rel == .lt then 1 else 0)
          d := {d with lo := some (max lo (d.lo.getD lo))}
    ds := ds.insert k d
  return ds

/-- Narrow both ends of every relation. Repeating after a choice lets the
second summand use the remaining budget and propagates disequalities. -/
private def propagate (cs : Array Constraint) (d : Domains) : Domains := Id.run do
  let mut d := d
  for _ in [:min 12 (cs.size+1)] do
    let prev := d
    for c in cs do
      d := update d c.lhs c.rhs c.rel true
      d := update d c.rhs c.lhs c.rel false
      if c.rel == .eq then
        d := update d c.rhs c.lhs .eq true
        d := update d c.lhs c.rhs .eq false
    if d == prev then break
  return d

private def pickNumber (d : Domain) (idx : Nat) : Option Int := Id.run do
  let lo := d.lo.getD (min 0 (d.hi.getD 0))
  let hi := d.hi.getD (lo+255)
  let edges := #[lo,lo+1,hi-1,hi,0,1,-1,lo+2,lo+8]
  for i in [:edges.size] do
    let n := edges[(i+idx)%edges.size]!
    if d.lo.all (· ≤ n) && d.hi.all (n ≤ ·) && !d.banned.contains n then return some n
  for i in [:d.banned.length+1] do
    let n := lo + i
    if d.hi.all (n ≤ ·) && !d.banned.contains n then return some n
  return none

private def numeral (t : Expr) (n : Int) : MetaM Expr := do
  if t.isConstOf `Nat then return mkNatLit n.toNat
  if t.isConstOf `Int then return mkIntLit n
  let e ← mkNumeral t n.natAbs
  if n < 0 then return ← mkAppM `Neg.neg #[e]
  return e

/-- Small-domain values still provide diversity in unconstrained positions. -/
private def seed (t : Expr) (idx : Nat) : MetaM Expr := do
  let n := head t
  if n == `Bool then return toExpr (idx % 2 != 0)
  if n == `String then return toExpr (if idx == 0 then "" else toString idx)
  if n == `Lean.Name then return toExpr (if idx == 0 then Name.anonymous else Name.mkSimple s!"n{idx}")
  if numeric n then
    let m := (← getLitValueModulus? t).getD (2^64)
    let xs := #[0,1,2,8,165,170,m-1]
    return ← numeral t xs[idx%xs.size]!
  if let some (.inductInfo i) := (← getEnv).find? n then
    if !i.ctors.isEmpty then
      let ctor := i.ctors[idx % i.ctors.length]!
      let c := mkAppN (mkConst ctor t.getAppFn.constLevels!) (t.getAppArgs.extract 0 i.numParams)
      let (args,_,result) ← forallMetaTelescope (← inferType c)
      if ← isDefEq result t then
        for arg in args do
          unless ← arg.mvarId!.isAssigned do
            let ty ← instantiateMVars (← inferType arg)
            arg.mvarId!.assign (← mkDefault ty)
        let v ← instantiateMVars (mkAppN c args)
        if !v.hasMVar then return v
  mkDefault t

private def choose (t : Expr) (d : Domain) (idx : Nat) : MetaM (Expr × Domain) := do
  if let some v := d.fixed then return (v,d)
  if numeric (head t) then
    let some n := pickNumber d idx | failure
    return (← numeral t n, {d with lo := some n, hi := some n})
  for i in [:d.avoid.length+1] do
    let v ← seed t (idx+i)
    if !d.avoid.contains v then return (v,{d with fixed := some v})
  failure

private structure Plan where
  cs : Array Constraint
  keys : Array Key
  domains : Domains
  deriving Inhabited

private def prepare (s : Search) (p : Array Atom) : MetaM Plan := do
  let mut cs ← p.flatMapM (compileAtom s)
  let mut ds : Domains := {}
  let mut keys := #[]
  for c in cs do
    for k in c.lhs.keys ++ c.rhs.keys do
      if ds.contains k then continue
      keys := keys.push k
      ds := ds.insert k (← initial k s.cfg.maxBuffer)
      if let .elem x i := k then
        let size := Key.size x
        unless ds.contains size do
          keys := keys.push size
          ds := ds.insert size (← initial size s.cfg.maxBuffer)
        cs := cs.push ⟨.lt,num i,var size⟩
  return ⟨cs,keys,propagate cs ds⟩

private abbrev Values := Std.HashMap Key Expr

private def buildBuffer (x t : Expr) (idx : Nat) (vs : Values) : MetaM Expr := do
  let ty := elemType t
  let size := ((vs[Key.size x]?.bind number?).map Int.toNat).getD #[0,1,1,2][idx%4]!
  let mut xs := #[]
  if size != 0 then
    let zero ← seed ty 0
    xs := Array.replicate size zero
    if !vs.contains (.size x) && idx%4 >= 2 then xs := xs.set! (size-1) (← seed ty 1)
    for (k,v) in vs do
      if let .elem y i := k then
        if x == y && i < size then xs := xs.set! i v
  let l ← mkListLit ty xs.toList
  if t.isAppOf `List then return l
  let a ← mkAppM `Array.mk #[l]
  return if t.isConstOf `ByteArray then mkApp (mkConst `ByteArray.mk) a else a

private def row (f : Frame) (p : Plan) (r : Nat) : MetaM (Array Expr) := do
  let mut ds := p.domains
  let mut vs : Values := {}
  for k in p.keys, j in [:p.keys.size] do
    let d := ds.getD k {}
    let (v,d') ← choose (← k.type) d (if r < 4 then r else (r + j) % 9)
    vs := vs.insert k v
    if d' != d then ds := propagate p.cs (ds.insert k d')
  let mut vals := #[]
  for x in f.fields, j in [:f.fields.size] do
    let idx := if j == 0 then r%7 else (r/7 + (j-1)*(r%7))%7
    let t := (← inferType x).replaceFVars (f.fields.extract 0 j) vals
    let v ← if let some v := vs[Key.field x]? then pure v
      else if buffer (head t) then buildBuffer x t idx vs
      else if ← isProp t then mkDecideProof t
      else seed t idx
    vals := vals.push v
  return f.args.map (·.replaceFVars f.fields vals)

/-- Try one row on each path before varying the boundary choices. Relax
guidance before relaxing the postcondition. The caller rechecks every premise. -/
def search (type : Expr) (mutation : Option Mutation)
    (checkRow : Array Expr → MetaM (Option String)) (cfg : Config := {}) : MetaM (Option String) := do
  let s : Search := ⟨← getEnv,cfg⟩
  openType type cfg.recordDepth {} fun f post => do
    let both := cross cfg.maxBranches
    let mut pre := anyPath
    for h in f.premises do pre := both pre (paths s h true cfg.unfoldDepth)
    let target := both pre (paths s post false cfg.unfoldDepth)
    let diff ← match mutation with
      | some m => guidance s f post m
      | none => pure #[]
    let mut ps := #[]
    for p in both diff target ++ both diff pre ++ target ++ pre ++ anyPath do
      if ps.size >= cfg.maxBranches then break
      if !ps.contains p then ps := ps.push p
    let plans ← ps.mapM (prepare s)
    let mut seen : Std.HashSet (Array Expr) := {}
    for i in [:cfg.maxBranches] do
      try
        let args ← row f plans[i%plans.size]! (i/plans.size)
        if seen.contains args || args.any (fun a => a.hasFVar || a.hasMVar) then continue
        seen := seen.insert args
        if let some r ← checkRow args then return some r
      catch ex =>
        trace[Meta.debug] "Rejected candidate {i}: {ex.toMessageData}"
    return none

/-- Pretty printing long lists elides the tail, which is often the interesting
part of a protocol buffer. Show every nonzero byte with its offset instead. -/
partial def renderValue (v : Expr) : MetaM String := do
  if v.isAppOfArity `ByteArray.mk 1 && v.appArg!.isAppOfArity `Array.mk 2 then
    if let some xs ← getListLit? v.appArg!.appArg! then
      let mut cells := #[]
      for x in xs, i in [:xs.size] do
        if number? x != some 0 then cells := cells.push s!"[{i}]={(← ppExpr x).pretty}"
      return s!"ByteArray(size={xs.size}, zero-filled, writes=[{String.intercalate ", " cells.toList}])"
  let env ← getEnv
  if let some (.ctorInfo c) := env.find? (head v) then
    if c.numFields > 0 && v.getUsedConstants.contains `ByteArray.mk then
      let names := ((getStructureInfo? env c.induct).map (·.fieldNames)).getD #[]
      if names.size != c.numFields then
        let args ← (v.getAppArgs.toList.drop c.numParams).mapM renderValue
        return s!"{c.name}({String.intercalate ", " args})"
      let mut fields := #[]
      for n in names, x in v.getAppArgs[c.numParams:] do
        fields := fields.push s!"{n} := {← renderValue x}"
      return "{ " ++ String.intercalate ", " fields.toList ++ " }"
  return (← ppExpr v).pretty

end LeanAudit.ConstrainGen
