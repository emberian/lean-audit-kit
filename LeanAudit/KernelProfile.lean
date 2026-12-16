import LeanAudit.Common

open Lean

namespace LeanAudit.KernelProfile

structure Sample where
  decl : Name
  moduleName : Name
  rawHeartbeats : Nat
  nanos : Nat
  nestedRefs : Array Name := #[]
  deriving Inhabited, ToJson

/-- Keep the pure kernel call between the IO reads, even in optimized builds. -/
@[noinline] private def check (env : Kernel.Environment) (decl : Declaration)
    (cancel : Option IO.CancelToken) : IO (Except Kernel.Exception Kernel.Environment) :=
  pure (env.addDeclCore 0 0 decl cancel)

/-- Recheck just the signature and proof against the existing kernel environment.
The generated environment is discarded. This is a profiler, not a trust check. -/
def measure (env : Environment) (d : TheoremVal) : IO Sample := do
  let k := env.toKernelEnv
  let name := d.name ++ `_leanAuditReplay
  if k.find? name |>.isSome then throw <| .userError s!"replay name collision: {name}"
  let decl := Declaration.thmDecl { d with name, all := [name] }
  let start ← IO.monoNanosNow
  let (result, rawHeartbeats) ← withHeartbeats (check k decl none)
  let nanos := (← IO.monoNanosNow) - start
  if let .error e := result then throw <| .userError (← e.toMessageData {} |>.toString)
  let moduleName := ((env.getModuleIdxFor? d.name).map fun i =>
    env.header.moduleNames[i.toNat]!).getD env.mainModule
  let nestedRefs := d.value.getUsedConstants.filter fun n => n != d.name && d.name.isPrefixOf n
  return { decl := d.name, moduleName, rawHeartbeats, nanos, nestedRefs := nestedRefs.qsort Name.lt }

structure Group where
  decl : Name
  members : Array Name
  rawHeartbeats : Nat
  nanos : Nat
  deriving Inhabited, ToJson

/-- Partition samples by nested proof references. A name prefix by itself
is insufficient. If two ancestors refer to a child, use the closest one.
Prefix length strictly decreases on parent edges. -/
def groups (samples : Array Sample) : Array Group := Id.run do
  let mut parents : Std.HashMap Name Name := {}
  for s in samples do
    for n in s.nestedRefs do
      if n != s.decl && s.decl.isPrefixOf n &&
          (parents.getD n .anonymous).isPrefixOf s.decl then
        parents := parents.insert n s.decl
  let mut sums : Std.HashMap Name Group := {}
  for s in samples do
    let mut n := s.decl
    while let some p := parents[n]? do n := p
    let g := sums.getD n ⟨n, #[], 0, 0⟩
    sums := sums.insert n ⟨n, g.members.push s.decl, g.rawHeartbeats+s.rawHeartbeats, g.nanos+s.nanos⟩
  return sums.values.toArray.qsort fun a b =>
    if a.rawHeartbeats == b.rawHeartbeats then Name.lt a.decl b.decl else a.rawHeartbeats > b.rawHeartbeats

end LeanAudit.KernelProfile
