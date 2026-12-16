# Lean Audit Kit · 15 December 2026

**The strongest optimization lead is repeated lookup in the verifier.** The recursive verifier can rescan the full decoded program for each jump. The apparent duplicate recursion in the V3 machine deserves a different diagnosis. Lean 4.36.0 shares that result in compiled code.

## Live runs

| Artifact set | Definitions | IR bodies | Theorems | P0 | P1 | P2 | Errors |
|---|---:|---:|---:|---:|---:|---:|---:|
| [Warm text](showcase/warm.txt) · [JSON](showcase/warm.json) | 107 | 596 | 15 | 0 | 18 | 62 | 0 |
| [Five-module text](showcase/live.txt) · [JSON](showcase/live.json) | 259 | 1,066 | 277 | 0 | 22 | 163 | 0 |

The warm run loaded `LeanSVM.SBPF.Peephole` and `LeanSVM.Compiler.RegAlloc` directly from `~/dev/lean-svm/.lake/build/lib/lean`. The warm tree lacked `SBPF.V3Machine`, `SBPF.RequisiteVerifier` and `Verify.SepHeap`. Compiling against it also failed to resolve the implementation of `Hygiene.auditNamespace`. The second run used a consistent build of all five modules and their dependencies in `.lake/fresh`. The two runs overlap and differ in generated IR. Keep their counts separate. Both testbeds stayed read-only.

### What to investigate

- **Verifier.** `checkAllDecoded → checkInsnJumpTarget → checkRelativeTarget → hasSlotStart → List.any` places a linear membership search inside recursion. With many jumps to late slots this can grow quadratically. Build a slot-start index once and compare verifier outcomes and timings on jump-heavy inputs.
- **Peephole and register allocation.** Both runs found `List.contains`, `List.any` and a local `List.find?` callback in `peepholePass`. Measure label-set growth before changing its representation. `allocateRegisters` also reaches `Array.toList` and `List.any` through `r5Conflicts`. The five-module run found two possible reuse sites for `alu32Reg` and `alu64Imm` in a specialized peephole loop.
- **V3 execution.** The [typed equation and IR](showcase/v3.txt) show two occurrences of `v3MachineRun bytes n vs`, one in the scrutinee and one in the `none` arm. IR computes `x_8` once and returns it on `none`. This rules out the proposed exponential recurrence from these two occurrences in this build. The recursive call still precedes `v3MachineStep?`, leaving stack depth proportional to fuel. Consider a tail-recursive worker with an equivalence proof.
- **Proof health.** Of 277 theorems, 155 are axiom-free. All remaining dependencies are within `propext`, `Classical.choice` and `Quot.sound`. No specification warnings fired. Four terms crossed the duplication threshold, including `v3ApplyCoreStraight_eq` (3,847 DAG nodes, 153,769 tree nodes) and `SepHeap.witness_3acct_sep_decide._proof_1_1` (391 and 10,775). These are structural sizes. They do not establish kernel checking time.

The 22 P1 findings comprise 15 loop/search paths and seven non-tail self-calls, including specialized library code. Of 163 P2 findings, 78 are boxes and 78 are unboxes. These count static instructions. Tagged scalar conversions can be allocation-free. The remaining seven are the two reuse candidates, four proof terms and the optimized duplicate.

## Design and interpretation

- **IRFbip** queries `Lean.IR.findEnvDecl` and falls back to imported IR entries for stubs and compiler workers. It tracks constructor layouts, projections and RC operations along branches, separates join definitions from jumps and checks reachability back to each block, including direct tail returns. Reuse requires equal object-slot, USize-slot and scalar-byte counts. Unknown layouts are skipped. RC and layout evidence identifies candidates, since dynamic ownership and aliasing can prevent reuse.
- **AlgoPathology** opens typed binders in `MetaM` and recovers recursive bodies from Lean's unfolding equalities. Sibling alternatives are exclusive. A scrutinee can execute with any arm. The pass follows same-module helpers and local closures from recursion and loop callbacks. It cannot prove input-size relationships, path feasibility or the cost of arbitrary higher-order calls.
- **ProofHealth** visits kernel `thmInfo` values, memoizes structural `Expr` sizes and saturates the unshared tree at 1,000,000 nodes. Defaults flag DAGs of at least 10,000 nodes or trees of at least 10,000 nodes and 25× the DAG. `collectAxioms` supplies exact transitive sets. Signature checks are syntactic and count dependencies in later binder types as uses.
- **Ranking.** P0 covers unapproved axioms, holes and duplicate recursion lacking evidence of sharing. P1 covers native reduction, non-tail calls, sharing risks, repeated scans, large DAGs and direct vacuity. P2 covers lower-priority review candidates. A single surviving IR self-call downgrades a duplicate to P2. Missing executable IR limits coverage. The JSON reports the number of bodies actually inspected.

## Verification

`lake build` and `lake test` passed on Lean 4.36.0. [Tests.lean](LeanAudit/Tests.lean) checks exact rule multisets on compiled examples, constructed kernel expressions and explicit IR fragments. **30/30 seeded cases matched and 0/27 clean controls raised a finding** in the tested pass. All four command smoke tests passed. This measures the fixture set only.

Run `./showcase/run.sh ~/dev/lean-svm` to build, test, regenerate both reports and check the expected call paths and V3 evidence. The preparation script uses `lean --deps` and `lean -R ... -o ...` with scratch outputs. No detector reads Lean or C source text.
