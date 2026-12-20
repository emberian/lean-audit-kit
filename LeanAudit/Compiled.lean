import LeanAudit.CSimpAudit
import LeanAudit.Twins

open Lean Lean.IR

namespace LeanAudit.Compiled

/-- Positions in the emitted IR ABI, including erased arguments, numbered from one. -/
structure Slot where
  fn : Name
  pos : Nat
  deriving Inhabited, BEq, Hashable, ToJson

structure Step where
  slot : Slot
  owner : Name
  deriving Inhabited, ToJson

structure Rescan where
  path : Array Step
  unchangedOnAllDirectSelfCalls : Bool
  deriving Inhabited, ToJson

structure Rewrite where
  theoremName : Name
  original : Name
  replacement : Name
  originalCallers : Array Name
  replacementCallers : Array Name
  /-- Callers mentioning the original (and not the replacement) in their typed body
  that directly call the replacement in IR. -/
  corroborated : Array Name := #[]
  deriving Inhabited, ToJson

/-- The old receiver and the result both flow to one constructor. -/
structure Retained where
  caller : Name
  receiver : String
  result : String
  calls : Array Name
  sink : Name
  deriving Inhabited, ToJson

structure Evidence where
  bodies : Nat := 0
  selected : Nat := 0
  retained : Array Retained := #[]
  rescans : Array Rescan := #[]
  rewrites : Array Rewrite := #[]
  deriving Inhabited, ToJson

private structure Edge where
  src : Slot
  dst : Slot
  beforeBackEdge : Bool
  deriving Inhabited

private structure PairSite where
  receiver : VarId
  result : VarId
  target : Slot
  sink : Name
  deriving Inhabited

private structure Context where
  fn : Name
  params : Std.HashMap VarId Nat
  incs : List VarId := []
  cons : Std.HashSet VarId := {}
  tails : Std.HashMap VarId VarId := {}

private structure Facts where
  blocks : Std.HashMap JoinPointId (Context × FnBody) := {}
  jumps : List JoinPointId := []
  changed : Std.HashSet Slot := {}
  calls : NameSet := {}
  pairs : Array PairSite := #[]
  edges : Array Edge := #[]
  scans : Std.HashSet Slot := {}
  deriving Inhabited

private partial def packedWith (x y : VarId) : FnBody → Option Name
  | .vdecl _ _ (.ctor ci args) _ =>
    if args.contains (.var x) && args.contains (.var y) then some ci.name else none
  | .dec z _ _ _ k => if z != x && z != y then packedWith x y k else none
  | _ => none

/-- Return the formals passed unchanged to a later direct recursive call.
Union at alternatives happens *after* visiting each branch. We do not infer
argument identity through join parameters. Captured formals keep their identity. -/
private partial def collect (ctx : Context) (b : FnBody) (s : Facts) :
    Facts × Std.HashSet VarId := Id.run do
  let next := {ctx with incs := []}
  match b with
  | .inc x n _ false k =>
    return collect (if n > 0 then {ctx with incs := x :: ctx.incs} else ctx) k s
  | .jdecl j _ v k => return collect ctx k {s with blocks := s.blocks.insert j (next, v)}
  | .jmp j _ => return ({s with jumps := j :: s.jumps}, {})
  | .case _ x _ alts =>
    let mut out := s
    let mut back := {}
    for a in alts do
      let child := match a with
        | .ctor ci _ => if ci.name == `List.cons then {next with cons := ctx.cons.insert x} else next
        | _ => next
      let (s', bs) := collect child a.body out
      out := s'
      back := bs.fold (fun acc y => acc.insert y) back
    return (out, back)
  | .vdecl x _ (.proj 1 y) k =>
    if ctx.cons.contains y then return collect {next with tails := ctx.tails.insert x y} k s
    return collect next k s
  | .vdecl result _ (.fap f args) k =>
    let (s', bs) := collect next k s
    let mut out := {s' with calls := s'.calls.insert f}
    let mut back := bs
    for i in [:args.size] do
      if f == ctx.fn then
        let same := match args[i]! with
          | .var y => ctx.params[y]? == some (i+1)
          | _ => false
        if !same then out := {out with changed := out.changed.insert ⟨f, i+1⟩}
      let .var y := args[i]! | continue
      if ctx.incs.contains y then
        if let some sink := packedWith y result k then
          out := {out with pairs := out.pairs.push ⟨y, result, ⟨f, i+1⟩, sink⟩}
      if f == ctx.fn then
        if ctx.params[y]? == some (i+1) then back := back.insert y
        if let some z := ctx.tails[y]? then
          if ctx.params[z]? == some (i+1) then
            out := {out with scans := out.scans.insert ⟨f, i+1⟩}
      else if let some pos := ctx.params[y]? then
        let e := Edge.mk ⟨ctx.fn, pos⟩ ⟨f, i+1⟩ (bs.contains y)
        out := {out with edges := out.edges.push e}
    return (out, back)
  | _ =>
    if b.isTerminal then return (s, {})
    return collect next b.body s

/-- A join declaration does not execute its body. Visit only reachable
blocks, at most once even when there are back edges. -/
private def reachable (ctx : Context) (b : FnBody) : Facts := Id.run do
  let mut s := (collect ctx b {}).1
  let mut seen : Std.HashSet JoinPointId := {}
  while let j :: js := s.jumps do
    s := {s with jumps := js}
    if seen.contains j then continue
    seen := seen.insert j
    let some (localCtx, v) := s.blocks[j]? | continue
    s := (collect localCtx v s).1
  return s

private abbrev Links := Std.HashMap Slot (Array Slot)

private def paths (links : Links) (starts : Links) (scans : Std.HashSet Slot)
    (changed : Std.HashSet Slot) (owner : Name → Name) : Array Rescan := Id.run do
  let mut paths := #[]
  let roots := starts.keys.toArray.qsort fun a b =>
    if a.fn == b.fn then a.pos < b.pos else Name.lt a.fn b.fn
  for root in roots do
    let mut seen : Std.HashSet Slot := ({} : Std.HashSet Slot).insert root
    let mut q := (starts.getD root #[]).map (fun dst => (dst, [root]))
    let mut i := 0
    while i < q.size do
      let (slot, prev) := q[i]!
      i := i + 1
      if seen.contains slot then continue
      seen := seen.insert slot
      let path := slot :: prev
      if scans.contains slot then
        paths := paths.push (Rescan.mk (path.reverse.toArray.map fun t => ⟨t, owner t.fn⟩) (!changed.contains root))
        continue
      for dst in links.getD slot #[] do q := q.push (dst, path)
  return paths

/-- Resolve a receiver through wrappers consisting solely of an owned
parameter forwarded to a full application immediately returned. Match exact
primitive names and argument positions, including Array's erased type slot. -/
private def updatePath (bodies : Std.HashMap Name Decl) (start : Slot) : Option (Array Name) := do
  let mut seen : NameSet := {}
  let mut path := #[]
  let mut cur := start
  while !seen.contains cur.fn do
    seen := seen.insert cur.fn
    path := path.push cur.fn
    if (cur.fn == `Array.push || cur.fn == `Array.set) && cur.pos == 2 ||
        cur.fn == `ByteArray.push && cur.pos == 1 then return path
    let .fdecl _ ps _ (.vdecl r _ (.fap f args) (.ret (.var y))) _ ← bodies[cur.fn]? | none
    guard (r == y)
    let p ← ps[cur.pos-1]?
    guard (!p.borrow && p.ty.isPossibleRef)
    let idx ← args.findIdx? (· == .var p.x)
    cur := ⟨f, idx+1⟩
  none

/-- Follow only actual full applications between supplied bodies. No name
heuristics for scans, no rewriting through the current environment. -/
def analyze (ds : Array (Name × Decl)) (report : Name → Bool)
    (entries : Array Compiler.CSimp.Entry := #[]) : Evidence := Id.run do
  let mut selected := 0
  let mut owners : Std.HashMap Name Name := {}
  let mut bodies : Std.HashMap Name Decl := {}
  let mut pairs : Array (Name × PairSite) := #[]
  let mut links : Links := {}
  let mut starts : Links := {}
  let mut changed : Std.HashSet Slot := {}
  let mut scans : Std.HashSet Slot := {}
  let mut callers : Std.HashMap Name (Array Name) := {}
  let relevant := entries.foldl (fun (s : NameSet) e =>
    (s.insert e.fromDeclName).insert e.toDeclName) {}
  for (m,d) in ds do
    let .fdecl fn ps _ b _ := d | continue
    if owners.contains fn then continue
    owners := owners.insert fn m
    bodies := bodies.insert fn d
    let mut params : Std.HashMap VarId Nat := {}
    for i in [:ps.size] do params := params.insert ps[i]!.x (i+1)
    let s := reachable { fn, params } b
    if report fn then
      selected := selected + 1
      for pair in s.pairs do pairs := pairs.push (fn,pair)
    for slot in s.changed do changed := changed.insert slot
    for e in s.edges do
      links := links.insert e.src ((links.getD e.src #[]).push e.dst)
      if report fn && e.beforeBackEdge then
        starts := starts.insert e.src ((starts.getD e.src #[]).push e.dst)
    for slot in s.scans do scans := scans.insert slot
    if report fn && !entries.isEmpty then
      for f in s.calls do
        if relevant.contains f then callers := callers.insert f ((callers.getD f #[]).push fn)
  let mut retained := #[]
  for (caller,p) in pairs do
    if let some path := updatePath bodies p.target then
      retained := retained.push (Retained.mk caller (toString p.receiver) (toString p.result) path p.sink)
  let mut rewrites := #[]
  for e in entries do
    let originalCallers := (callers.getD e.fromDeclName #[]).qsort Name.lt
    let replacementCallers := (callers.getD e.toDeclName #[]).qsort Name.lt
    if !originalCallers.isEmpty || !replacementCallers.isEmpty then
      rewrites := rewrites.push (Rewrite.mk e.thmName e.fromDeclName e.toDeclName originalCallers replacementCallers #[])
  return {
    bodies := owners.size
    selected
    retained := retained
    rescans := paths links starts scans changed (owners.getD · .anonymous)
    rewrites := rewrites.qsort (fun a b => Name.lt a.theoremName b.theoremName) }

/-- Use the complete loaded project to establish absence of callers. Only
the reporting roots are restricted by module and declaration selection.
Keep the existing --follow argument-path census separate. -/
def findings (env : Environment) (modules : Array Name) (accepts : Name → Bool)
    (roots : CSimpAudit.Roots) : Findings := Id.run do
  let rewrites := CSimpAudit.csimpMap env
  let entries := (Compiler.CSimp.ext.getState env).map
  let source := fun n => (entries.find? n).map fun e =>
    (Twins.moduleOf env e.thmName).getD env.mainModule
  let mut fs := #[]
  for (fn, info) in roots do
    fs := fs ++ CSimpAudit.missed rewrites fn info.graph source
  let mut ds := #[]
  let mut names := #[]
  for i in [:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]!
    if Twins.coreModule m then continue
    for d in IRFbip.moduleDecls env i do ds := ds.push (m, d)
    names := names ++ env.header.moduleData[i]!.constNames
  for d in IR.getDecls env do ds := ds.push (env.mainModule, d)
  for (n, _) in env.constants.map₂ do names := names.push n
  let report := fun n => accepts n && (modules.isEmpty ||
    (Twins.moduleOf env n).any modules.contains)
  return fs ++ CSimpAudit.unwired env rewrites ds names report roots

def inspect (env : Environment) (modules : Array Name) (accepts : Name → Bool)
    (follow : Option Name) : Evidence := Id.run do
  let selected := fun m => if modules.isEmpty then !Twins.coreModule m else modules.contains m
  let ms := env.header.moduleNames.filter fun m => selected m || follow.any (·.isPrefixOf m)
  let mut ds := #[]
  let mut roots : NameSet := {}
  for m in ms do
    let some idx := env.getModuleIdx? m | continue
    for d in IRFbip.moduleDecls env idx do
      ds := ds.push (m,d)
      if selected m && accepts d.name then roots := roots.insert d.name
  if modules.isEmpty then
    for d in IR.getDecls env do
      ds := ds.push (env.mainModule, d)
      if accepts d.name then roots := roots.insert d.name
  let entries : Array Compiler.CSimp.Entry := (Compiler.CSimp.ext.getState env).map.fold (fun acc _ e =>
    if let some idx := env.getModuleIdxFor? e.thmName then
      let m := env.header.moduleNames[idx.toNat]!
      if modules.any (·.getRoot == m.getRoot) || ms.contains m then acc.push e else acc
    else if modules.isEmpty then acc.push e else acc) #[]
  let evidence := analyze ds roots.contains entries
  let rewrites := evidence.rewrites.map fun w =>
    let corroborated := w.replacementCallers.filter fun fn =>
      match env.find? fn with
      | some (.defnInfo d) =>
        let cs := d.value.getUsedConstants
        cs.contains w.original && !cs.contains w.replacement
      | _ => false
    {w with corroborated}
  return {evidence with rewrites}

def Evidence.text (ev : Evidence) : String := Id.run do
  let mut lines := #[s!"Compiled graph | {ev.selected} selected of {ev.bodies} bodies | {ev.rescans.size} list rescan paths | {ev.retained.size} retained updates | {ev.rewrites.size} csimp pairs with calls"]
  for p in ev.retained do
    lines := lines.push s!"retained  {p.caller}  inc {p.receiver} → {p.calls} → {p.sink} stores {p.receiver} and {p.result}"
  for r in ev.rescans do
    let names := r.path.toList.map fun s => s!"{s.slot.fn}#{s.slot.pos}"
    let kind := if r.unchangedOnAllDirectSelfCalls then "all self-calls" else "some self-calls"
    lines := lines.push (s!"rescan ({kind})  " ++ String.intercalate " → " names)
  for w in ev.rewrites do
    lines := lines.push s!"csimp  {w.original} → {w.replacement} | {w.originalCallers.size} original callers, {w.replacementCallers.size} replacement callers, {w.corroborated.size} typed-to-IR matches"
  return String.intercalate "\n" lines.toList

end LeanAudit.Compiled
