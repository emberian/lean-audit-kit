import LeanAudit.AlgoPathology
import LeanAudit.Probe

open Lean Meta

namespace LeanAudit.KernelBarriers

/-- In Lean 4.37, `while` and `repeat` call the class method with the
standard Loop instance. Its `Lean.Loop.forIn` reaches the opaque core of
`repeatM`. Check the instance at the call site so ordinary finite loops
and custom instances do not count. -/
private def usesLoop (body : Expr) (refs : Array Name) : Bool :=
  refs.contains `Lean.Loop.forIn || refs.contains `Lean.Loop.forIn.loop ||
    (refs.contains `Lean.instForInLoopUnitOfMonad &&
      (body.find? fun e => e.isAppOfArity `ForIn.forIn 4 &&
        e.appArg!.isAppOf `Lean.instForInLoopUnitOfMonad).isSome)

private def returnsIO (type : Expr) : MetaM Bool :=
  forallTelescope type fun _ result => do
    let head := (← whnfR result).getAppFn.constName?
    return head == some `IO || head == some `EIO || head == some `BaseIO

/-- Only opaque parents qualify. Total recursive definitions can also
have a partial compiler helper, and abstract interfaces can be opaque
without having a runtime implementation of either kind. -/
private def barrierKind? (env : Environment) (d : OpaqueVal) : Option String :=
  if isExtern env d.name then some "@[extern] opaque"
  else if (env.find? (Compiler.mkUnsafeRecName d.name)).any (·.isPartial) then some "partial"
  else none

private def witness (path : List Name) : String :=
  String.intercalate " → " (path.reverse.map fun n => toString (privateToUserName n))

/-- Multi-source breadth-first search gives one shortest dependency path
per barrier. Reversed paths share their tails. Scope selects roots only.
Follow project signatures and definition bodies, never theorem proofs or
opaque placeholder values. -/
def auditScope (env : Environment) (decls : Array Name) : MetaM Findings := do
  let mut queue : Array (Name × List Name) := #[]
  let mut seen : Std.HashSet Name := {}
  for n in decls do
    let some (.thmInfo _) := env.find? n | continue
    if seen.contains n || !Probe.project env n || isPrivateName n || Twins.hidden env n then continue
    seen := seen.insert n
    queue := queue.push (n, [])
  let mut findings := #[]
  let mut i := 0
  while i < queue.size do
    let (n, parents) := queue[i]!
    let path := n :: parents
    i := i + 1
    let some ci := env.find? n | continue
    let mut deps := ci.type.getUsedConstants
    match ci with
    | .defnInfo d =>
      let refs := d.value.getUsedConstants
      deps := deps ++ refs
      if usesLoop d.value refs then
        if (← AlgoPathology.executable env d) && !(← returnsIO d.type) then
          findings := findings.push ⟨.P1, "proof.opaque_while_in_spec", n,
            s!"uses kernel-opaque while/repeat via Lean.Loop.forIn in the statement cone of theorem {witness path}. Use bounded structural recursion or a fold over a finite range."⟩
    | .opaqueInfo d =>
      if let some kind := barrierKind? env d then
        unless ← isProp d.type do
          findings := findings.push ⟨.P1, "proof.partial_or_extern_in_spec", n,
            s!"{kind} declaration in the statement cone of theorem {witness path}. The kernel cannot unfold its runtime implementation."⟩
    | _ => pure ()
    for c in deps do
      if seen.contains c || !Probe.project env c then continue
      seen := seen.insert c
      queue := queue.push (c, path)
  return findings

end LeanAudit.KernelBarriers
