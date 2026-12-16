import LeanAudit.Ownership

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

private structure Site where
  state : Ownership.State
  liveAfter : CFG.Vars
  loops : List Nat
  deriving Inhabited

private structure Context where
  sites : Std.HashMap VarId Site := {}
  refs : CFG.Vars := {}
  escaping : CFG.Vars := {}
  deriving Inhabited

private def analyze (ps : Array Param) (info : CFG.LoopInfo)
    (borrowed : Name → Nat → Bool) : Context := Id.run do
  let g := info.graph
  let facts := Ownership.solve g ps borrowed
  let loops := info.levels
  let mut sites := {}
  let mut refs : CFG.Vars := {}
  let mut escaping : CFG.Vars := {}
  for p in ps do
    if p.ty.isPossibleRef then refs := refs.insert p.x
  for (_,params) in g.joins.values do
    for p in params do
      if p.ty.isPossibleRef then refs := refs.insert p.x
  for i in g.order do
    let node := g.nodes[i]!
    if let .vdecl x ty _ _ := node.instr then
      if ty.isPossibleRef then refs := refs.insert x
      let live := facts.live[node.succ.head!]!
      sites := sites.insert x (Site.mk (facts.before[i]!.getD {}) live loops[i]!)
    match node.instr with
    | .ret (.var x) | .set _ _ (.var x) _ => escaping := escaping.insert x
    | .vdecl _ _ (.ctor _ args) _ | .vdecl _ _ (.pap _ args) _
    | .vdecl _ _ (.reuse _ _ _ args) _ =>
      for x in CFG.vars args do escaping := escaping.insert x
    | _ => pure ()
  -- Propagate storage/return evidence backwards through jump arguments.
  let links := g.order.flatMap g.bindings
  let mut changed := true
  while changed do
    changed := false
    for (x,a) in links do
      let .var y := a | continue
      if escaping.contains x && !escaping.contains y then
        escaping := escaping.insert y
        changed := true
  return {sites, refs, escaping}

private def witness (site : Site) (x : VarId) : Option String := do
  let .shared y i _ ← site.state[x]? | none
  return s!"inc {y} at IR node {i} (Unique → Shared)"

-- Only projections and field reference increments may intervene before
-- release. Passing the aggregate to another function disqualifies it.
private partial def projectedThenReleased (x : VarId) (k : FnBody)
    (fields : List VarId := []) : Bool :=
  match k with
  | .vdecl y _ (.proj _ z) k | .vdecl y _ (.uproj _ z) k
  | .vdecl y _ (.sproj _ _ z) k => z == x && projectedThenReleased x k (y :: fields)
  | .inc y _ _ _ k => fields.contains y && projectedThenReleased x k fields
  | .dec z c _ false _ => z == x && c == 1 && !fields.isEmpty
  | .del z _ => z == x && !fields.isEmpty
  | _ => false

private structure Flow where
  isStruct : Name → Bool := fun _ => true
  layouts : Layouts := {}
  released : List (VarId × CtorInfo) := []
  retained : CFG.Vars := {}
  projected : Std.HashMap VarId VarId := {}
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

private def updateSource (s : Flow) (site : Site) (ci : CtorInfo) (args : Array Arg) : Option (VarId × VarId) := do
  guard (s.isStruct ci.name.getPrefix)
  for a in args do
    let .var x := a | continue
    let some src := s.projected[x]? | continue
    if let some old := s.layouts[src]? then
      if ci.name == old.name then
        if (witness site src).isSome then return (src, src)
        if (witness site x).isSome then return (src, x)
  none

private def tailReturn (x : VarId) : FnBody → Bool
  | .ret (.var y) => x == y
  | _ => false

private partial def visit (n : Name) (g : Context) (b : FnBody) (s : Flow)
    (fs : Findings) : Findings := Id.run do
  match b with
  | .jdecl _ ps v k =>
    let locals := ps.foldl (fun (a : Std.HashSet VarId) p => a.insert p.x) {}
    let fs := visit n g v { s with retained := {}, released := [], locals } fs
    return visit n g k s fs
  | .case _ x _ alts =>
    let mut result := fs
    for a in alts do
      let ls := match a with
        | .ctor ci _ => s.layouts.insert x ci
        | .default _ => s.layouts
      result := visit n g a.body { s with layouts := ls } result
    return result
  | .inc x count _ persistent k =>
    let retained := if count > 0 && !persistent then s.retained.insert x else s.retained
    return visit n g k { s with retained } fs
  | .dec x count _ persistent k =>
    let mut released := s.released
    if !persistent && count > 0 && !s.retained.contains x then
      if let some ci := s.layouts[x]? then released := (x, ci) :: released
    return visit n g k { s with released, layouts := s.layouts.erase x } fs
  | .vdecl x ty e k =>
    let mut out := fs
    let some site := g.sites[x]? | return fs
    let mut next := { s with locals := s.locals.insert x }
    match e with
    | .ctor ci args =>
      if ty.isPossibleRef && ci.isRef then
        if let some (y, old) := s.released.find? (fun p => compatible p.2 ci) then
          out := out.push ⟨.P2, "ir.reuse", n, s!"dec {y} ({old.name}) then {x} := {ci.name}, layout ({ci.size}, {ci.usize}, {ci.ssize})"⟩
          next := { next with released := s.released.filter (·.1 != y) }
        if let some (src, field) := updateSource s site ci args then
          out := out.push ⟨.P1, "ir.sharing", n, s!"{(witness site field).getD ""} before {x} := {ci.name} rebuilding fields from {src}"⟩
        next := { next with layouts := s.layouts.insert x ci }
    | .reset _ y =>
      next := { next with layouts := s.layouts.erase y, released := s.released.filter (·.1 != y) }
    | .reuse y ci _ _ =>
      next := { next with layouts := (s.layouts.erase y).insert x ci, released := s.released.filter (·.1 != y) }
    | .proj _ src => next := { next with projected := s.projected.insert x src }
    | .fap f args =>
      if f == n && !tailReturn x k then
        let ctor := match k with
          | .vdecl r _ (.ctor ci fields) (.ret (.var z)) =>
            if r == z && fields.contains (.var x) then some ci.name else none
          | _ => none
        if let some name := ctor then
          out := out.push ⟨.P1, "ir.tailModuloCons", n, s!"self-call {x} feeds returned {name}"⟩
        else out := out.push ⟨.P1, "ir.nonTail", n, s!"self-call producing {x} has a continuation"⟩
      if let some y := receiver f args then
        if let some why := witness site y then
          if site.liveAfter.contains y then
            out := out.push ⟨.P1, "ir.sharing", n, s!"{why} before {x} := {f}, receiver {y} remains live"⟩
    | _ => pure ()
    if let loop :: _ := site.loops then
      let j := s!"loop {loop}"
      match e with
      | .fap f _ =>
        if (`Lean.Elab.Tactic.evalTactic).isPrefixOf f then
          out := out.push ⟨.P2, "ir.evalTactic", n, s!"{j} repeatedly dispatches {f}"⟩
      | .ctor ci _ =>
        if ty.isPossibleRef && ci.isRef && projectedThenReleased x k then
          out := out.push ⟨.P2, "ir.deforest", n, s!"{j} projects and releases {x} := {ci.name}"⟩
      | .pap f args =>
        let variant := args.any fun a => match a with
          | .var y => s.locals.contains y
          | _ => false
        let kind := if variant then "local captures" else "loop-invariant captures"
        let live := (CFG.vars args).filter fun y => g.refs.contains y && site.liveAfter.contains y
        let escape := if g.escaping.contains x then ", stored or returned" else ""
        let rule := if live.isEmpty then "ir.pap" else "ir.liveCapture"
        out := out.push ⟨.P2, rule, n, s!"{j} creates {x} := pap {f} ({kind}, live references {live}{escape})"⟩
      | .box _ y => out := out.push ⟨.P2, "ir.box", n, s!"{j} boxes {y} into {x}"⟩
      | .unbox y => out := out.push ⟨.P2, "ir.unbox", n, s!"{j} unboxes {y} into {x}"⟩
      | _ => pure ()
    return visit n g k next out
  | _ =>
    if b.isTerminal then return fs
    return visit n g b.body s fs

/-- Compare equation-level duplication with the count of direct self-call
sites surviving compilation. A single remaining call can be shared by branches. -/
partial def selfCalls (n : Name) (b : FnBody) : Nat :=
  match b with
  | .vdecl _ _ (.fap f _) k => (if f == n then 1 else 0) + selfCalls n k
  | .jdecl _ _ v k => selfCalls n v + selfCalls n k
  | .case _ _ _ alts => alts.foldl (fun count a => count + selfCalls n a.body) 0
  | _ => if b.isTerminal then 0 else selfCalls n b.body

def inspect (d : Decl) (layouts : Layouts := {}) (isStruct : Name → Bool := fun _ => true)
    (borrowed : Name → Nat → Bool := fun _ _ => false) (info : Option CFG.LoopInfo := none) : Findings :=
  match d with
  | .fdecl n ps _ b _ =>
    let cfg := match info with
      | some cfg => cfg
      | none => (CFG.build b).loopInfo (· == n)
    let g := analyze ps cfg borrowed
    let locals := ps.foldl (fun (a : Std.HashSet VarId) p => a.insert p.x) {}
    visit n g b { layouts, isStruct, locals } #[]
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

def audit (d : Decl) (info : Option CFG.LoopInfo := none) : CoreM Findings := do
  let env ← getEnv
  return inspect d (← parameterLayouts env d) (fun n => (getStructureInfo? env n).isSome)
    (fun f i => (findEnvDecl env f).any fun callee => callee.params[i]?.any (·.borrow)) info

end LeanAudit.IRFbip
