import LeanAudit.Twins

open Lean Meta
namespace LeanAudit.Probe

def project (env : Environment) (n : Name) : Bool :=
  !(Twins.moduleOf env n).any Twins.coreModule

def predicate (env : Environment) (n : Name) : Bool :=
  project env n && match env.find? n with
  | some (.defnInfo d) => d.type.getForallBody.isProp
  | _ => false

/-- Roll back messages, assignments, caches and declarations between experiments. -/
def isolated (x : MetaM α) : MetaM α := do
  let m ← get
  let s ← getThe Core.State
  try x finally
    set m
    set s

def bounded (limit : Nat) (x : MetaM α) : MetaM α :=
  withCurrHeartbeats <| withTheReader Core.Context (fun ctx => { ctx with maxHeartbeats := limit }) x

-- The native interruption counter is thread-local and cumulative. It is
-- distinct from IO.getNumHeartbeats. Never inherit another replay's spend.
@[noinline] private def checkOnce (work : Unit → Except Kernel.Exception α) :
    BaseIO (Except Kernel.Exception α) := do
  return work ()

def check (work : Unit → Except Kernel.Exception α) : BaseIO (Except Kernel.Exception α) := do
  let task ← BaseIO.asTask (checkOnce work) .dedicated
  return task.get

def validated (type proof : Expr) (limit : Nat) : MetaM Bool := do
  if proof.hasMVar || proof.hasSorry || proof.hasFVar then return false
  let name ← mkFreshUserName `auditProbe
  let levelParams := (collectLevelParams (collectLevelParams {} type) proof).params.toList
  let k := (← getEnv).toKernelEnv
  let decl := Declaration.thmDecl {name, levelParams, type, value := proof}
  return (← check fun _ => k.addDeclCore limit.toUSize 0 decl none).isOk

/-- Tactic success alone is insufficient. Check the resulting closed proof
against the original statement, including when search used a delta expansion. -/
def prove? (type : Expr) (tac : TSyntax `tactic) (limit := 60000)
    (expanded : Option Expr := none) : MetaM (Option Expr) := isolated <| withLCtx {} {} do
  tryCatchRuntimeEx (do
    bounded limit do
      let goal ← mkFreshExprMVar (expanded.getD type)
      let (pending, _) ← Elab.runTactic goal.mvarId! tac
      if !pending.isEmpty then return none
      let p ← instantiateMVars goal
      if ← validated type p limit then return some p
      return none
  ) (fun _ => return none)

def expand (env : Environment) (e : Expr) (depth : Nat := 3) : Expr := Id.run do
  let mut result := e
  for _ in [:depth] do
    let next := result.replace fun a => do
      let .const c ls := a.getAppFn | none
      guard (predicate env c && !recExt.isTagged env c)
      let some (.defnInfo d) := env.find? c | none
      return (d.value.instantiateLevelParams d.levelParams ls).beta a.getAppArgs
    if next == result then break
    result := next
  return result

def rename (names : Std.HashMap Name Name) (e : Expr) : Expr :=
  e.replace fun sub => match sub with
    | .const c ls => (names[c]?).map (Expr.const · ls)
    | _ => none

def dependentModules (env : Environment) (seeds : Std.HashSet Nat) : Array Nat := Id.run do
  let nMods := env.header.moduleData.size
  let mut nameToIdx : Std.HashMap Name Nat := {}
  for i in [:nMods] do
    nameToIdx := nameToIdx.insert env.header.moduleNames[i]! i
  let mut reaches := Array.replicate nMods false
  for i in [:nMods] do
    if seeds.contains i then
      reaches := reaches.set! i true
    else
      let imps := env.header.moduleData[i]!.imports
      if imps.any fun imp => (nameToIdx[imp.module]?.map fun j => reaches[j]!).getD false then
        reaches := reaches.set! i true
  let mut out := #[]
  for i in [:nMods] do
    if reaches[i]! then out := out.push i
  return out
end LeanAudit.Probe
