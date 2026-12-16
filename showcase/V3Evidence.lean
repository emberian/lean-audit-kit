import LeanAudit
import LeanSVM.SBPF.V3Machine

open Lean Meta LeanAudit

-- Reproduce the distinction between a duplicated recursive expression
-- in Lean's equation and the actual computation selected by codegen.
run_meta do
  let n := `LeanSVM.SBPF.V3Machine.v3MachineRun
  let some u ← getUnfoldEqnFor? n | throwError "no unfolding equation"
  let some (d@(.fdecl _ _ _ body _)) := IR.findEnvDecl (← getEnv) n
    | throwError "missing IR body"
  unless (← AlgoPathology.summarize (← getConstInfoDefn n)).duplicate &&
      IRFbip.selfCalls n body == 1 do
    throwError "recursive computation changed, recheck the report"
  logInfo m!"{(← getConstInfo u).type}"
  logInfo m!"{d}"
