import LeanAudit.Common
import Lean.Util.SCC

open Lean Lean.IR

namespace LeanAudit.CFG

abbrev Vars := Std.HashSet VarId

def vars (args : Array Arg) : Array VarId :=
  args.filterMap fun | .var x => some x | _ => none

def operands : IR.Expr → Array VarId
  | .ctor _ a | .fap _ a | .pap _ a => vars a
  | .ap x a | .reuse x _ _ a => (vars a).push x
  | .reset _ x | .proj _ x | .uproj _ x | .sproj _ _ x | .box _ x
  | .unbox x | .isShared x => #[x]
  | .lit _ => #[]

def uses : FnBody → Array VarId
  | .vdecl _ _ e _ => operands e
  | .set x _ y _ => (vars #[y]).push x
  | .uset x _ y _ | .sset x _ _ y _ _ => #[x,y]
  | .inc x .. | .dec x .. | .del x _ | .case _ x .. | .setTag x .. => #[x]
  | .ret a => vars #[a]
  | .jmp _ a => vars a
  | _ => #[]

structure Node where
  instr : FnBody
  succ : List Nat
  deriving Inhabited

structure Graph where
  nodes : Array Node := #[]
  joins : Std.HashMap JoinPointId (Nat × Array Param) := {}
  entry : Nat := 0
  order : Array Nat := #[]
  deriving Inhabited

/-- Number instructions in postorder. A declaration registers a jump
target but introduces no fallthrough edge to its body. -/
private partial def add (b : FnBody) : StateM Graph Nat := do
  let mut next := []
  match b with
  | .jdecl j ps v k =>
    let id ← add v
    modify fun g => {g with joins := g.joins.insert j (id,ps)}
    return ← add k
  | .case _ _ _ alts =>
    for a in alts do next := (← add a.body) :: next
  | _ => if !b.isTerminal then next := [← add b.body]
  let id := (← get).nodes.size
  modify fun g => {g with nodes := g.nodes.push ⟨b,next⟩}
  return id

def build (b : FnBody) : Graph := Id.run do
  let (entry,g) := (add b).run {}
  let mut nodes := g.nodes
  let mut todo := [entry]
  let mut seen : Std.HashSet Nat := {}
  let mut order := #[]
  while let i :: rest := todo do
    todo := rest
    if seen.contains i then continue
    seen := seen.insert i
    order := order.push i
    let node := nodes[i]!
    if let .jmp j _ := node.instr then
      let some (dst,_) := g.joins[j]? | continue
      nodes := nodes.set! i {node with succ := [dst]}
    todo := nodes[i]!.succ ++ todo
  return {g with entry, nodes, order}

/-- Simultaneous substitution at a jump, including erased slots. -/
def Graph.bindings (g : Graph) (i : Nat) : Array (VarId × Arg) := Id.run do
  let .jmp j args := g.nodes[i]!.instr | return #[]
  let some (_,ps) := g.joins[j]? | return #[]
  return (ps.zip args).map fun (p,a) => (p.x,a)

def Graph.calls (g : Graph) : List Name :=
  g.order.toList.filterMap fun i => match g.nodes[i]!.instr with
    | .vdecl _ _ (.fap f _) _ => some f
    | _ => none

/-- A loop header is entered from outside its SCC. Peel it and repeat
inside a single-entry region. Count an irreducible SCC only once. -/
private partial def nest (succ : Nat → List Nat) (entry : Nat) (vs : List Nat)
    (depths : Array (List Nat)) : Array (List Nat) := Id.run do
  let mut result := depths
  for part in Lean.SCC.scc vs succ do
    let h :: _ := part | continue
    if part.length == 1 && !(succ h).contains h then continue
    let members := Std.HashSet.ofList part
    let mut headers : Std.HashSet Nat := {}
    if members.contains entry then headers := headers.insert entry
    for i in part do result := result.set! i (h :: result[i]!)
    if part.length == 1 then continue
    for i in vs do
      if members.contains i then continue
      for j in succ i do
        if members.contains j then headers := headers.insert j
    let [header] := headers.toList | continue
    let inner := fun i => (succ i).filter fun j => j != header && members.contains j
    -- Preserve all entries from the removed header with a synthetic root.
    result := nest inner header part result
  return result

/-- A recursive call has a virtual edge to entry for loop analysis only.
Retain the real continuation for non-tail calls. -/
def Graph.loops (g : Graph) (recursive : Name → Bool) : Array (List Nat) :=
  let succ := fun i =>
    let node := g.nodes[i]!
    match node.instr with
    | .vdecl _ _ (.fap f _) _ => if recursive f then g.entry :: node.succ else node.succ
    | _ => node.succ
  Id.run do
    let mut levels := nest succ g.entry g.order.toList (Array.replicate g.nodes.size [])
    -- A non-tail continuation executes once per returning frame. Follow
    -- real successors only, without leaking into the base-case sibling.
    let some outer := levels[g.entry]!.getLast? | return levels
    let mut todo := []
    for i in g.order do
      let node := g.nodes[i]!
      if let .vdecl _ _ (.fap f _) _ := node.instr then
        if recursive f then todo := node.succ ++ todo
    while let i :: rest := todo do
      todo := rest
      if levels[i]!.contains outer then continue
      levels := levels.set! i (levels[i]! ++ [outer])
      todo := g.nodes[i]!.succ ++ todo
    return levels

structure LoopInfo where
  graph : Graph
  levels : Array (List Nat)
  deriving Inhabited

def Graph.loopInfo (g : Graph) (recursive : Name → Bool) : LoopInfo :=
  ⟨g, g.loops recursive⟩

end LeanAudit.CFG
