import LeanAudit.Common

open Lean Lean.IR

namespace LeanAudit.IRFbip

abbrev Layouts := Std.HashMap VarId CtorInfo

private def compatible (a b : CtorInfo) : Bool :=
  a.isRef && a.size == b.size && a.usize == b.usize && a.ssize == b.ssize

/-- Only use source types when the IR signature still lines up. Do not infer
the size of an arbitrary object from its erased IR type. -/
def parameterLayouts (env : Environment) (d : Decl) : CoreM Layouts := do
  let some (.defnInfo v) := env.find? d.name | return {}
  if v.type.getForallArity != d.params.size then return {}
  let mut t := v.type
  let mut layouts := {}
  for p in d.params do
    let dom := t.bindingDomain!
    t := t.bindingBody!
    if p.borrow || !p.ty.isPossibleRef then continue
    let some n := dom.getAppFn.constName? | continue
    let some info := getStructureInfo? env n | continue
    if info.fieldNames.size < 2 && info.parentInfo.isEmpty then continue
    let some (.inductInfo ind) := env.find? n | continue
    let [ctor] := ind.ctors | continue
    let ci := (← Compiler.LCNF.getCtorLayout ctor).ctorInfo
    layouts := layouts.insert p.x (⟨ci.name, ci.cidx, ci.size, ci.usize, ci.ssize⟩ : CtorInfo)
  return layouts

private inductive Block where
  | entry
  | jp (j : JoinPointId)
  deriving BEq, Hashable, Inhabited

private instance : ToString Block where
  toString
    | .entry => "self-tail loop"
    | .jp j => toString j

private abbrev Edges := Std.HashMap Block (Array Block)

/-- A nested join declaration is not a control transfer. Lean 4.36 can
also leave tail recursion as a full call immediately followed by return. -/
private partial def targets (n : Name) (b : FnBody) : Array Block :=
  match b with
  | .jmp j _ => #[.jp j]
  | .vdecl x _ (.fap f _) (.ret (.var y)) =>
    if f == n && x == y then #[.entry] else #[]
  | .case _ _ _ alts => alts.flatMap fun a => targets n a.body
  | _ => if b.isTerminal then #[] else targets n b.body

private partial def graph (n : Name) (b : FnBody) (g : Edges) : Edges :=
  match b with
  | .jdecl j _ v k => graph n k (graph n v (g.insert (.jp j) (targets n v)))
  | .case _ _ _ alts => alts.foldl (fun s a => graph n a.body s) g
  | _ => if b.isTerminal then g else graph n b.body g

private def backEdge (n : Name) (g : Edges) (j : Block) (b : FnBody) : Bool := Id.run do
  let mut todo := (targets n b).toList
  let mut seen : Std.HashSet Block := {}
  while let t :: rest := todo do
    if t == j then return true
    todo := rest
    if seen.contains t then continue
    seen := seen.insert t
    todo := (g.getD t #[]).toList ++ todo
  return false

private structure Flow where
  isStruct : Name → Bool := fun _ => true
  layouts : Layouts := {}
  released : List (VarId × CtorInfo) := []
  incs : List VarId := []
  projected : Std.HashMap VarId VarId := {}
  loop : Option Block := none
  locals : Std.HashSet VarId := {}
  deriving Inhabited

private def receiver (f : Name) (args : Array Arg) : Option VarId := do
  let op ← [`Array.set, `Array.set!, `Array.push, `ByteArray.push, `Std.HashMap.insert,
      `Std.DHashMap.Internal.Raw₀.insert].find?
    (·.isPrefixOf f)
  -- HashMap also takes BEq/Hashable dictionaries before the receiver.
  let some (.var x) := (if op == `Std.HashMap.insert || op == `Std.DHashMap.Internal.Raw₀.insert then args[args.size - 3]?
    else args.find? (· != .erased)) | none
  return x

private def updateSource (s : Flow) (ci : CtorInfo) (args : Array Arg) : Option (VarId × VarId) := do
  guard (s.isStruct ci.name.getPrefix)
  for a in args do
    let .var x := a | continue
    let some src := s.projected[x]? | continue
    if let some old := s.layouts[src]? then
      if ci.name == old.name then
        if s.incs.contains src then return (src, src)
        if s.incs.contains x then return (src, x)
  none

private def tailReturn (x : VarId) : FnBody → Bool
  | .ret (.var y) => x == y
  | _ => false

private partial def visit (n : Name) (g : Edges) (b : FnBody) (s : Flow)
    (fs : Findings) : Findings := Id.run do
  match b with
  | .jdecl j ps v k =>
    let loop := if backEdge n g (.jp j) v then some (Block.jp j) else none
    let locals := ps.foldl (fun (a : Std.HashSet VarId) p => a.insert p.x) {}
    let fs := visit n g v { s with incs := [], released := [], loop, locals } fs
    return visit n g k s fs
  | .case _ x _ alts =>
    let mut result := fs
    for a in alts do
      let ls := match a with
        | .ctor ci _ => s.layouts.insert x ci
        | .default _ => s.layouts
      let lp := s.loop.filter fun j => backEdge n g j a.body
      result := visit n g a.body { s with layouts := ls, incs := [], loop := lp } result
    return result
  | .inc x count _ persistent k =>
    let incs := if count > 0 && !persistent then x :: s.incs else s.incs
    return visit n g k { s with incs } fs
  | .dec x count _ persistent k =>
    let mut released := s.released
    if !persistent && count > 0 && !s.incs.contains x then
      if let some ci := s.layouts[x]? then released := (x, ci) :: released
    return visit n g k { s with released, incs := [], layouts := s.layouts.erase x } fs
  | .vdecl x ty e k =>
    let mut out := fs
    let mut next := { s with incs := [], locals := s.locals.insert x }
    match e with
    | .ctor ci args =>
      if ty.isPossibleRef && ci.isRef then
        if let some (y, old) := s.released.find? (fun p => compatible p.2 ci) then
          out := out.push ⟨.P2, "ir.reuse", n, s!"dec {y} ({old.name}) then {x} := {ci.name}, layout ({ci.size}, {ci.usize}, {ci.ssize})"⟩
          next := { next with released := s.released.filter (·.1 != y) }
        if let some (src, field) := updateSource s ci args then
          out := out.push ⟨.P1, "ir.sharing", n, s!"inc {field} before {x} := {ci.name} rebuilding fields from {src}"⟩
        next := { next with layouts := s.layouts.insert x ci }
    | .reset _ y =>
      next := { next with layouts := s.layouts.erase y, released := s.released.filter (·.1 != y) }
    | .reuse y ci _ _ =>
      next := { next with layouts := (s.layouts.erase y).insert x ci, released := s.released.filter (·.1 != y) }
    | .proj _ src => next := { next with projected := s.projected.insert x src }
    | .fap f args =>
      if f == n && !tailReturn x k then
        out := out.push ⟨.P1, "ir.nonTail", n, s!"self-call producing {x} has a continuation"⟩
      if let some y := receiver f args then
        if s.incs.contains y then
          out := out.push ⟨.P1, "ir.sharing", n, s!"inc {y} before {x} := {f} on the same receiver"⟩
    | _ => pure ()
    if let some j := s.loop then
      match e with
      | .pap f args =>
        let variant := args.any fun a => match a with
          | .var y => s.locals.contains y
          | _ => false
        let kind := if variant then "local captures" else "loop-invariant captures"
        out := out.push ⟨.P2, "ir.pap", n, s!"{j} creates {x} := pap {f} ({kind})"⟩
      | .box _ y => out := out.push ⟨.P2, "ir.box", n, s!"{j} boxes {y} into {x}"⟩
      | .unbox y => out := out.push ⟨.P2, "ir.unbox", n, s!"{j} unboxes {y} into {x}"⟩
      | _ => pure ()
    return visit n g k next out
  | _ =>
    if b.isTerminal then return fs
    return visit n g b.body { s with incs := [] } fs

/-- Compare equation-level duplication with the count of direct self-call
sites surviving compilation. A single remaining call can be shared by branches. -/
partial def selfCalls (n : Name) (b : FnBody) : Nat :=
  match b with
  | .vdecl _ _ (.fap f _) k => (if f == n then 1 else 0) + selfCalls n k
  | .jdecl _ _ v k => selfCalls n v + selfCalls n k
  | .case _ _ _ alts => alts.foldl (fun count a => count + selfCalls n a.body) 0
  | _ => if b.isTerminal then 0 else selfCalls n b.body

def inspect (d : Decl) (layouts : Layouts := {}) (isStruct : Name → Bool := fun _ => true) : Findings :=
  match d with
  | .fdecl n ps _ b _ =>
    let g := graph n b (({} : Edges).insert .entry (targets n b))
    let loop := if backEdge n g .entry b then some Block.entry else none
    let locals := ps.foldl (fun (a : Std.HashSet VarId) p => a.insert p.x) {}
    visit n g b { layouts, isStruct, loop, locals } #[]
  | .extern .. => #[]

/-- Module-system imports may export only an extern stub to findEnvDecl.
Fall back to the same module's loaded interpreter IR, including specializations. -/
def moduleDecls (env : Environment) (idx : ModuleIdx) : Array Decl :=
  let ds := declMapExt.getModuleIREntries env idx
  if ds.isEmpty then declMapExt.getModuleEntries env idx else ds

def find? (env : Environment) (n : Name) : Option Decl := do
  if let some (d@(.fdecl ..)) := findEnvDecl env n then return d
  let i ← env.getModuleIdxFor? n
  (moduleDecls env i).find? (·.name == n)

def audit (d : Decl) : CoreM Findings := do
  let env ← getEnv
  return inspect d (← parameterLayouts env d) (fun n => (getStructureInfo? env n).isSome)

end LeanAudit.IRFbip
