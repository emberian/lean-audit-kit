import LeanAudit.CFG

open Lean Lean.IR

namespace LeanAudit.Cost

structure Estimate where
  decl : Name
  degree : Nat
  path : List Name
  /-- One set of possible input positions per loop, outermost first. -/
  inputs : List (List Nat)
  feedback : Bool
  deriving Inhabited, ToJson

def Estimate.text (e : Estimate) : String :=
  let label := if e.feedback then s!"depth {e.degree}, check cursor feedback" else s!"O(N^{e.degree}) candidate"
  s!"{label}  {String.intercalate " → " (e.path.map toString)}  inputs {e.inputs}"

private structure Function where
  graph : CFG.Graph
  params : Array Param
  calls : List Name
  deriving Inhabited

-- A bit per formal. Union at joins, never infer variation from a literal.
private abbrev Origins := Std.HashMap VarId Nat

private def dependencies (f : Function) : Origins := Id.run do
  let mut d : Origins := {}
  for i in [:f.params.size] do
    let p := f.params[i]!
    unless p.ty.isErased || p.ty.isVoid do d := d.insert p.x (1 <<< i)
  let mut changed := true
  while changed do
    changed := false
    for i in f.graph.order do
      let b := f.graph.nodes[i]!.instr
      let mut assignments := #[]
      if let .vdecl x _ e _ := b then assignments := assignments.push (x, CFG.operands e)
      for (x,a) in f.graph.bindings i do assignments := assignments.push (x, CFG.vars #[a])
      for (x,ys) in assignments do
        let old := d.getD x 0
        let val := ys.foldl (fun m y => m ||| d.getD y 0) old
        if val != old then
          changed := true
          d := d.insert x val
  return d

private structure Chain where
  path : List Name := []
  masks : List Nat := []
  feedback : Bool := false
  deriving Inhabited

private def compose (d : Origins) (args : Array Arg) (mask : Nat) : Nat := Id.run do
  let mut m := 0
  for i in [:args.size] do
    if mask.testBit i then
      if let .var x := args[i]! then m := m ||| d.getD x 0
  return m

-- Keep alternatives driven by different inputs. Otherwise a longer path
-- on a literal argument can hide an independent dynamic traversal.
private abbrev Choices := Std.HashMap (List Nat) Chain

private def recordChain (choices : Choices) (c : Chain) : Choices :=
  match c.masks with
  | [] => choices
  | _ :: _ =>
    let m := c.masks.take 2
    let old := choices.getD m {}
    if old.masks.length < c.masks.length then choices.insert m c else choices

/-- Does the next iteration take an inner call's result (or a direct
projection) in a slot involved in both loop guards? Such scans can be
amortized, e.g. a parser resuming at the end of the previous token. -/
private def feedbackSlots (n : Name) (g : CFG.Graph) : Origins := Id.run do
  let mut projections : Std.HashMap VarId VarId := {}
  let mut slots : Origins := {}
  for i in g.order do
    match g.nodes[i]!.instr with
    | .vdecl x _ (.proj _ y) _ => projections := projections.insert x y
    | .vdecl _ _ (.fap f args) _ =>
      if f != n then continue
      for j in [:args.size] do
        if let .var x := args[j]! then
          let y := projections.getD x x
          slots := slots.insert y (slots.getD y 0 ||| (1 <<< j))
    | _ => pure ()
  return slots

/-- Each recursive component contributes at most one call-loop level.
A branch confined to an exit cannot inherit the loop of its sibling. -/
private def summarize (n : Name) (f : Function) (component : NameSet)
    (loops : Array (List Nat)) (known : Std.HashMap Name Choices) : Choices × Choices := Id.run do
  let g := f.graph
  let d := dependencies f
  let feedback := feedbackSlots n g
  let mut guards : Std.HashMap Nat Nat := {}
  for i in g.order do
    let node := g.nodes[i]!
    let .case _ x _ _ := node.instr | continue
    for l in loops[i]! do
      if node.succ.any (fun j => !loops[j]!.contains l) && !guards.contains l then
        guards := guards.insert l (d.getD x 0)
  let all := d.values.foldl (· ||| ·) 0
  let mut best := known.getD n {}
  let mut own : Choices := {}
  for i in g.order do
    let levels := (loops[i]!.reverse.map (guards.getD · all)).filter (· != 0)
    let direct : Chain := { path := [n], masks := levels }
    best := recordChain best direct
    own := recordChain own direct
    let .vdecl x _ (.fap callee args) _ := g.nodes[i]!.instr | continue
    let some choices := known[callee]? | continue
    for inner in choices.values do
      if inner.path.contains n then continue
      let translated := (inner.masks.map (compose d args)).filter (· != 0)
      let m :: _ := translated | continue
      let outer := if component.contains callee then levels.drop 1 else levels
      let resumes := (feedback.getD x 0 &&& m &&& outer.headD 0) != 0
      let c : Chain := ⟨n :: inner.path,outer ++ translated,resumes || inner.feedback⟩
      best := recordChain best c
      if !outer.isEmpty then own := recordChain own c
  return (best,own)

structure Analysis where
  costs : Array Estimate := #[]
  roots : Std.HashMap Name CFG.LoopInfo := {}
  deriving Inhabited

/-- Discover reachable full applications, then solve callee-first. Within
mutual recursion propagate simple witness paths for at most |SCC| rounds. -/
def inspect (roots : Array Decl) (resolve : Name → Option Decl) : Analysis := Id.run do
  let mut graphs : Std.HashMap Name CFG.LoopInfo := {}
  let mut functions : Std.HashMap Name Function := {}
  let mut selected : NameSet := {}
  let mut todo := []
  for decl in roots do
    if let .fdecl n ps _ b _ := decl then
      let g := CFG.build b
      selected := selected.insert n
      functions := functions.insert n ⟨g,ps,g.calls⟩
      todo := g.calls ++ todo
  let mut seen := selected
  while let n :: rest := todo do
    todo := rest
    if seen.contains n then continue
    seen := seen.insert n
    let some (.fdecl _ ps _ b _) := resolve n | continue
    let g := CFG.build b
    functions := functions.insert n ⟨g,ps,g.calls⟩
    todo := g.calls ++ todo
  let mut known := {}
  let mut estimates := #[]
  let succ := fun n => functions[n]!.calls.filter functions.contains
  for part in Lean.SCC.scc functions.keys succ do
    let component := part.foldl (fun (s : NameSet) n => s.insert n) {}
    let mut info : Std.HashMap Name CFG.LoopInfo := {}
    for n in part do
      let cfg := functions[n]!.graph.loopInfo component.contains
      info := info.insert n cfg
      if selected.contains n then graphs := graphs.insert n cfg
    let mut localBest : Std.HashMap Name Choices := {}
    for round in [:part.length] do
      for n in part do
        let (best,own) := summarize n functions[n]! component info[n]!.levels known
        known := known.insert n best
        if round+1 == part.length && selected.contains n then localBest := localBest.insert n own
    for (n,choices) in localBest do
      -- Report one deepest witness per pair of outer guards.
      for c in choices.values do
        if c.masks.length < 2 then continue
        let positions := List.range functions[n]!.params.size
        let inputs := c.masks.map fun m => (positions.filter m.testBit).map (·+1)
        estimates := estimates.push (Estimate.mk n c.masks.length c.path inputs c.feedback)
  let costs := estimates.qsort fun a b =>
    if a.degree != b.degree then a.degree > b.degree
    else if a.decl != b.decl then Name.lt a.decl b.decl else a.inputs < b.inputs

  return ⟨costs,graphs⟩

def analyze (roots : Array Decl) (resolve : Name → Option Decl) : Array Estimate :=
  (inspect roots resolve).costs

end LeanAudit.Cost
