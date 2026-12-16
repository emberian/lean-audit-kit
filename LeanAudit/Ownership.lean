import LeanAudit.CFG

open Lean Lean.IR

namespace LeanAudit.Ownership

/-- Counts local ownership tokens, not the runtime reference count. An
owned parameter may already have aliases outside this function. -/
inductive Count where
  | dead
  | unique
  | shared (source : VarId) (site extra : Nat)
  | unknown
  deriving BEq, Inhabited

abbrev State := Std.HashMap VarId Count

private def increment (s : Count) (x : VarId) (i n : Nat) : Count :=
  match s with
  | .unique => .shared x i n
  | .shared y j k => .shared y j (k+n)
  | _ => s

private def decrement (s : Count) (n : Nat) : Count :=
  match s with
  | .shared y j k => if k > n then .shared y j (k-n) else if k == n then .unique else .dead
  | .unique => .dead
  | _ => s

/-- Backward may-liveness. Substitute only live jump parameters, in
parallel, so a swap cannot introduce spurious dependencies. -/
def liveness (g : CFG.Graph) : Array CFG.Vars := Id.run do
  let mut live := Array.replicate g.nodes.size ({} : CFG.Vars)
  let mut changed := true
  while changed do
    changed := false
    for i in g.order.reverse do
      let node := g.nodes[i]!
      let mut s : CFG.Vars := {}
      for j in node.succ do
        for x in live[j]! do s := s.insert x
      if let .jmp .. := node.instr then
        let after := s
        for (x,_) in g.bindings i do s := s.erase x
        for (x,a) in g.bindings i do
          if after.contains x then
            if let .var y := a then s := s.insert y
      else
        if let .vdecl x .. := node.instr then s := s.erase x
        for x in CFG.uses node.instr do s := s.insert x
      -- The transfer is monotone and starts at the empty set.
      if s.size > live[i]!.size then
        changed := true
        live := live.set! i s
  return live

private def transfer (g : CFG.Graph) (i : Nat) (s : State)
    (borrowed : Name → Nat → Bool) : State := Id.run do
  match g.nodes[i]!.instr with
  | .inc x n _ false _ =>
    if n == 0 then return s
    return s.insert x (increment (s.getD x .unknown) x i n)
  | .dec x n _ false _ =>
    if n == 0 then return s
    return s.insert x (decrement (s.getD x .unknown) n)
  | .del x _ => return s.insert x .dead
  | .jmp .. =>
    let mut out := s
    for (x,a) in g.bindings i do
      let c := match a with
        | .var y => s.getD y .unknown
        | _ => Count.dead
      out := out.insert x c
    return out
  | .vdecl x ty e _ =>
    let mut out := s
    match e with
    | .fap f args =>
      for k in [:args.size] do
        if borrowed f k then continue
        if let .var y := args[k]! then out := out.insert y .unknown
    | .ctor .. | .reuse .. | .pap .. | .reset .. | .ap .. =>
      for y in CFG.operands e do out := out.insert y .unknown
    | _ => pure ()
    return out.insert x (if ty.isPossibleRef then .unique else .unknown)
  | .set _ _ (.var y) _ => return s.insert y .unknown
  | _ => return s

structure Facts where
  live : Array CFG.Vars
  before : Array (Option State)
  deriving Inhabited

/-- Forward must analysis. First arrival initializes a block. Disagreement
(including different increment sites) widens to unknown, bounding cycles
even if a loop adds tokens without releasing them. -/
def solve (g : CFG.Graph) (ps : Array Param)
    (borrowed : Name → Nat → Bool := fun _ _ => false) : Facts := Id.run do
  let live := liveness g
  let mut initial : State := {}
  for p in ps do
    if p.ty.isPossibleRef && !p.borrow then initial := initial.insert p.x .unique
  let mut before := (Array.replicate g.nodes.size none).set! g.entry (some initial)
  let mut todo := [g.entry]
  while let i :: rest := todo do
    todo := rest
    let out := transfer g i (before[i]!.getD {}) borrowed
    for j in g.nodes[i]!.succ do
      let prev := before[j]!
      let mut changed := prev.isNone
      let mut merged : State := {}
      for x in live[j]! do
        let a := out.getD x .unknown
        let old := (prev.getD out).getD x .unknown
        if a == old then merged := merged.insert x a
        else if old != .unknown then changed := true
      if changed then
        before := before.set! j (some merged)
        todo := j :: todo
  return ⟨live,before⟩

end LeanAudit.Ownership
