# Lean Audit Kit 0.3.0 · Design and results

15 December 2026

## 0.3.0 results

**Three loops are visible in the parallel-move scheduler.** The outer worker spends fuel, searches for a move, and scans pending sources while testing a candidate. Two other examples show why the inputs matter. A verifier checks successive instructions against the same list. A block builder resumes where the last scan stopped.

| Sample | Evidence from 0.3.0 | Interpretation |
|---|---|---|
| LeanSVM `Compiler.CodeGen` and `Compiler.Optimize` | 710 freshly compiled IR bodies, 146 nested paths, two live closure captures | The scheduler has three levels. The two closures in a `forwardOptPass` specialization both capture the still-live `x_334`. |
| LeanSVM `SBPF.RequisiteVerifier` | 32 proof terms, 1,806,715 raw heartbeats | Ten `decide` heads account for 1,765,916 (97.7%). Start with the generated proof of `witness_verify_valid_v3_passes` at 591,192. |
| ExitGame, six verification modules | 145 terms, 2,104,184 raw heartbeats, no nested cost paths | Twenty terms headed by `Lean.Omega.Constraint.not_sat'_of_isImpossible` account for 1,080,043 (51.3%). Nine in `AbstractJustMustExit` account for 444,416. |
| Trjitt, four modules on RC2 | 1,224 IR bodies, five nested paths, 863 terms | 147 equality transports in `Sbpf` account for 5,493,189 of 16,609,745 raw heartbeats. The peak is `decodeAtWithMode.match_6.congr_eq_125` at 122,416. |

These runs completed without analysis errors. The existing compiler artifacts gave 708 bodies and 145 paths. Both builds produced the same scheduler path and two live captures. The fresh verifier and ExitGame used source compiled into a separate directory. The ExitGame and Trjitt selections and dependency caveats match the study below. Counts include generated workers and proof helpers. To reproduce the compiler pair, run `--only ir --json pair.json LeanSVM.Compiler.CodeGen LeanSVM.Compiler.Optimize` with the fresh library path after the full driver. For the verifier use `--kernel LeanSVM.SBPF.RequisiteVerifier`. The tracked benchmark files below preserve the 0.2.0 measurements.

### Reading the cost witnesses

* **Parallel moves.** `emitParallelLocMovesLoop → Array.findIdx?.loop → Array.anyMUnsafe.any` has input sets `[[1], [2], [2]]`. In `LeanSVM/Compiler/CodeGen.lean`, fuel starts at four times the pending length plus 16. The two inner searches can stop early. The cubic candidate suggests testing adversarial move orders and measuring predicate calls before considering an index of outstanding sources. The warm module's imports differ from current source. The fresh build includes the new dependency.
* **Field retention.** In the fresh `forwardOptPass`, node 202 increments projected field `x_4` before the worker rebuilds `Func.mk` as `x_77` from `x_1`. That locates the reference to inspect when deciding whether to preserve the old structure. It does not establish that the whole structure was copied.
* **Repeated scanning.** In the fresh verifier, `checkAllDecoded → checkInsnJumpTarget → checkRelativeTarget → List.any…hasSlotStart` has input sets `[[4], [3]]`. The fourth argument shrinks while the third stays intact. This is the same quadratic risk found independently by the narrower argument-identity pass.
* **Separate dimensions.** Trjitt's `runFuel → stepInsn → GuestMem.storeWithCfg → storeExtRegions → findExtRegionIdxGo` connects slots 3 and 4. For repeated external stores, examine the number of executed steps times the number of regions inspected. A fixed small region count changes the scaling.
* **Cursor feedback.** Trjitt's `verifyBuildBlocksLoop → verifyScanBlockLoop` has two levels but carries the projected `endPc` back into the cursor slot. The source advances to the end of the scanned block. Charging a whole-program scan for each block would overcount. The text view reports depth and flags this case for review.

### How the analyses work

[CFG](LeanAudit/CFG.lean) numbers instructions in postorder. A join declaration registers its target. Only a jump transfers control there. The reachable graph keeps the real continuation and adds virtual recursive edges only for loop discovery. [Cost](LeanAudit/Cost.lean) uses Lean's Tarjan implementation on reachable full applications and again inside each function. It peels single-entry loop headers, counts an irreducible component once, and includes non-tail work during unwinding. Calls within one recursive component share a loop level. Simple paths propagate through mutual recursion for at most the component size.

A forward fixed point unions formal dependencies across operands and simultaneous jump bindings. Each level uses the first observed exit test, falling back to the available inputs when no exit test is visible. At a call, the callee's masks are translated through the actual arguments. Levels with no remaining input dependency drop out. The report keeps a deepest witness for each pair of outer input sets. The depth models one linear trip count per level. It cannot prove trip counts, independence, path feasibility or termination. Branching recursion may cost more, and shrinking partitions or fixed-width inputs may cost less. Opaque calls and indirect applications can hide work.

[Ownership](LeanAudit/Ownership.lean) computes backward may-liveness and forward local multiplicities on real edges. Jump arguments are substituted simultaneously. An increment records its original variable, node and excess count. Decrements subtract tokens. Conflicting counts or sites widen to unknown, and potentially consuming calls invalidate facts. [IRFbip](LeanAudit/IRFbip.lean) checks live receivers at modeled mutation operations and tracks the source of projected fields in structure rebuilds. A projected field can carry the increment even when the parent does not. A reference-valued binding starts with one modeled reference. This abstraction cannot establish heap uniqueness, dynamic reference counts or object sizes.

The same graph identifies live references captured by partial applications and follows storage and return evidence backwards through jumps. A closure can still escape through an unknown callee. The deforestation rule requires a reference constructor, projections and immediate release, allowing increments of projected fields. The tail-modulo-cons rule requires direct construction and return after a self-call. Repeated direct `evalTactic` dispatch is a review hint. Indirect tactic costs need elaboration traces.

Kernel clusters partition individual samples by module and the proof head after stripping outer binders, lets and metadata. Common heads share the labels `refl`, `decide` and `transport`. Other named heads retain their constant name. The reported peak identifies a term to inspect. Clusters measure whole declaration checks, including signatures. They cannot time a specific unfolding or reconstruct a tactic script. Summing clusters and theorem groups together would double count.

### Synthetic checks

Both toolchains passed the tests in [Tests.lean](LeanAudit/Tests.lean). They cover custom quadratic and cubic recursion, work on return, mutually recursive helpers, nested jumps, feedback, a library scan through a wrapper, increment provenance, projection churn, live captures, tail-modulo-cons and tactic dispatch. The compiled two-module fixture checks a cross-module scan and a consuming wrapper. **Zero false positives on the tested clean controls** includes literal-bound work, linear recursion, sequential scans, exit-only calls, unreachable joins, balanced or persistent increments, inconsistent predecessors, escaping aggregates and one-shot closures and tactics. This is a property of these fixtures. No population-wide false-positive rate was measured.

## 0.2.0 study and baseline

**The best place to start is the proof you think is cheap.** In the five-module LeanSVM sample, two executable witnesses accounted for 94.08% of kernel replay heartbeats. The most expensive individual term had only 440 distinct expression nodes. In ExitGame, changing one proof while preserving its exact signature cut its grouped replay cost by 93.1%. In Trjitt, one byte-array proof spread its cost across 90 declarations.

The compiler result worth acting on is a traversal in LeanSVM's dead-helper elimination. A reverse-ordered chain of 128 helpers took 68.0 ms to close under reachability. A scratch worklist reached the same labels in 0.35 ms. This experiment used the interpreter and a synthetic graph. It gives a concrete input for an upstream regression test.

[Recorded runs and paths](benchmarks/results/summary.json) · [Reachability samples](benchmarks/results/reachability.csv) · [Paired proof measurements](benchmarks/results/proof-comparison.json) · [Commands](README.md)

### What changed in 0.2.0

The original checks remain available. The new views address three questions that the old rule counts couldn't answer.

1. **What value gets traversed again in the compiled program?** Follow an argument across actual IR calls, through a helper or specialization, to recursion on a list tail. Distinguish an always-stable formal from an accumulator preserved on just one branch.
2. **Which theorem should a maintainer open?** Recheck each proof with the kernel, then attribute generated declarations to their referring theorem. Keep individual measurements so the grouping can be challenged.
3. **Which build did we measure?** Compare the requested source closure with the available artifact inventory. A green report on an old module can miss an entire new dependency.

I kept measured costs and paths separate from severity-ranked findings. A large proof may be a deliberate integration test. A retained array can be part of the API. CI can gate existing trust rules with `--fail-on P0` and archive the new evidence for review.

## Findings and experiments

### LeanSVM · Reachability depends on input order

The six-module compiler query reported four paths in 6,838 selected bodies, with 20,000 bodies available for following helpers. Two paths preserve the argument on every direct self-call. The other two preserve an accumulator on some branches.

* `expandReachableLabels#1 → List.foldl…expandReachableLabels.spec_0#2` passes the entire helper list back unchanged. The fold body also reaches specialized `List.elem` on an accumulator. The emitted membership worker belongs to `LeanSVM.SBPF.Peephole`. A specialization's name is a poor guide to the caller responsible for the cost.
* A specialized `LowerTrace.replay` loop passes slot 5 through `replay#7` to the second formal of a `List.find?` worker owned by `OptimizeProofs`. This is a lead for the warm build only. The recorded imports of `LowerTrace` differ from today's source. Rebuild before changing that code.

The current `LeanSVM/Compiler/Optimize.lean` at lines 1419–1433 explains the first result. Each round folds over every helper. A newly reached label is visible later in the same round. With calls from label i to i+1, a forward list can propagate all the way on its first pass. Reversing the same list lets the algorithm discover only one new label per pass. Growing list membership checks add work inside each pass.

[Reachability.lean](benchmarks/Reachability.lean) invokes the imported function, builds a hash index for the alternative, and checks sorted results against every expected label on every iteration. Timings include building the worklist index and exclude generating the input and checking results. Each cell is the median of three `lean -j2 --run` samples in milliseconds.

| Helpers | Existing forward | Existing reverse | Worklist reverse |
|---:|---:|---:|---:|
| 16 | 0.045 | 0.247 | 0.042 |
| 32 | 0.134 | 1.430 | 0.090 |
| 64 | 0.515 | 10.200 | 0.197 |
| 128 | 1.534 | 68.016 | 0.351 |

For an upstream change I would keep the original definition for proofs. Implement the fast path at the filtering boundary, prove the same membership predicate, and filter the original array in order. Account for duplicate labels, unknown targets, cycles and fuel before registering a compiler replacement. The prototype assumes unique labels. It establishes no general theorem about list order, native speed or end-to-end compiler time.

The fresh verifier run also recovered the v1 lead through IR alone. The path is `checkAllDecoded#3 → checkInsnJumpTarget#2 → checkRelativeTarget#2 → List.any…hasSlotStart.spec_0#2`. The third formal stays unchanged on all direct self-calls. The middle step uses a captured parameter in a reachable join body. Omitting join bodies lost this path during development. The tests now require a jump to that body.

### LeanSVM · Two small witnesses dominate replay

| Proof group | Terms | Raw heartbeats | Share |
|---|---:|---:|---:|
| `witness_v3_elf_verify_and_run` | 2 | 31,962,637 | 66.20% |
| `witness_v3_jmp32_be32_neg32_callReg` | 2 | 13,457,489 | 27.87% |
| `witness_verify_valid_v3_passes` | 2 | 591,302 | 1.22% |

The ELF witness's nested proof alone used 31,806,678 raw heartbeats with 440 DAG nodes and 5,625 unshared tree nodes. It crossed neither structural threshold. Both leading witnesses use `decide +kernel` in `LeanSVM/SBPF/V3Machine.lean` at lines 404–408 and 427–441. The ELF test computes emission, verification and execution. I would move closed integration witnesses to an explicitly built test leaf if edit latency matters, keeping kernel checking and the same CI coverage. First measure incremental builds to confirm the benefit.

### ExitGame · A cheaper proof of exactly the same proposition

Across six modules the hottest individual term belonged to `stutter_unwind_window_drop` (105,684 raw). The highest grouped cost belonged to `AbstractExitGame.bound`. Its own term took just 17,953 raw, while five nested proofs accounted for another 227,333. The next group, `econ_adaptive_coalition_grief_repellent_trace`, was close at 243,454.

[BoundDirect.lean](benchmarks/BoundDirect.lean) imports the original module and proves the proposition independently. It derives the smaller rank bound from transitivity, applies the induction hypothesis, and uses `Nat.add_le_add` with the fee inequality from the contract. This avoids five uses of arithmetic automation. A compile-time check compares the two kernel types structurally, rejects a direct reference to the original theorem and checks the new theorem's transitive axiom set.

| Same statement | Main DAG | Terms | Raw heartbeats | Median replay | Axioms |
|---|---:|---:|---:|---:|---|
| Original | 2,162 | 6 | 245,286 | 21.59 ms | `propext`, `Quot.sound` |
| Direct | 2,074 | 1 | 16,938 | 1.88 ms | none |

Both proofs were measured in the same imported environment in each of three processes. The main DAG shrank by only 4.1%. The grouped kernel work fell by a factor of 14.48. This is a candidate patch for one theorem. It gives no reason to impose a blanket rule against `omega`.

### Trjitt · One byte-array lemma accounts for a quarter of the sample

The largest individual replay was a helper of `Sbpf.memRegion_window_subsumes` at 385,359 raw. The grouping changes what I would optimize first.

| Group | Terms | Raw heartbeats | Share |
|---|---:|---:|---:|
| `FastByteSlab.baReadU64LE_write_self` | 90 | 4,278,323 | 25.76% |
| `FastByteSlab.baReadU32LE_write_self` | 29 | 1,263,848 | 7.61% |
| `Sbpf.memRegion_window_subsumes` | 6 | 1,038,544 | 6.25% |

In `Trjitt/FastByteSlab.lean` from line 381 the 64-bit proof splits a byte index eight ways and repeatedly discharges offset inequalities around writes. The next experiment is a generic interval lemma for reading a byte after a sequence of writes. Compare the total cost of that lemma plus both width-specific users against the existing groups. The profile identifies where to experiment. It cannot assign time to a particular tactic.

Fourteen project `@[csimp]` pairs had direct callers on at least one side. Thirteen callers of `Nat.pow` were all inside `FastBitVec`, including `fastPow` itself and the table initializer. The sole direct caller of `fastPow` was its boxed wrapper. No pair in these four modules had a corroborated typed-to-IR change. The module deliberately includes fallbacks, and this sample excludes the emitters. Calling these thirteen sites missed optimizations would be misleading. The [before](benchmarks/FixtureBase.lean) and [after](benchmarks/Fixture.lean) fixture shows the distinction on a real compiled pair.

## Build coverage

The source graph uses one umbrella entry per row. Edges outside its top-level module family are omitted. A stage has unit weight. These are structural constraints on local parallelism, with no time estimates attached.

| Family | Reachable | Outside | Longest chain | Zero slack | Most downstream dependents |
|---|---:|---:|---:|---:|---|
| LeanSVM | 275 | 17 | 45 | 56 | `Keccak256` 248 |
| ExitGame | 1,426 | 0 | 103 | 110 | `Layout` 1,344 |
| Trjitt | 94 | 1 | 19 | 27 | `AxiomGate` 83 |

* **ExitGame** reaches every local module. The reported chain goes from `Layout` through the core and verification layers, then ends in `AbstractWindDownFlatWitness → TypedHygieneCheck → HygieneCheck → ExitGame`. Moving frequently edited material out of the common layout module could reduce invalidation. The number of dependents bounds exposure, not actual Lake rebuilds.
* **LeanSVM** has separate regression and hygiene modules outside its umbrella. Confirm their own CI targets before treating them as gaps. Of 79 readable warm artifacts, 13 had different local import sets. For example, both `CodeGen` and `Driver` now import `SBPF.LongBranch`, absent from their recorded headers. Another 213 sources had no warm artifact.
* **Trjitt** leaves `Trjitt.Cli` outside the umbrella. Its Lake file gives the CLI a separate target. Within the Trjitt family, 32 artifacts lack a corresponding source, including `ZeroQuadratic`. The warm umbrella lacks 12 current direct imports. The build tree across all families contained 243 Lean 4.36.0 files and five 4.37.0-rc2 files by header. The 4.36 inventory correctly returned a partial report with exit 1 for those five incompatible files. That expected diagnostic is tested separately from the successful live audits.

## Architecture and evidence boundaries

**Compiled paths.** [Compiled.lean](LeanAudit/Compiled.lean) indexes actual full applications by function and one-based formal position. It tracks exact variable identity. A `List.cons` case, projection of field 1 and self-call on that tail establish a traversal. A backwards pass on each continuation records which formals can reach a later unchanged recursive call. Branches merge after inspection. A worklist visits jumped-to joins once, retaining captured formals. Breadth-first search emits one shortest path per reachable traversal slot and root, stopping at the first traversal along a path. Cycles terminate through visited slots. Helper expansion is opt-in across imported module prefixes. Join arguments, indirect calls, mutual recursion and correlations between guards remain sources of uncertainty. A path is evidence for review, never an asymptotic proof.

**Ownership.** The [Perceus paper](https://www.microsoft.com/en-us/research/publication/perceus-garbage-free-reference-counting-with-reuse/) and [Counting Immutable Beans](https://arxiv.org/abs/1908.05647) motivate tracking explicit references and liveness. In the pinned compiler, `Lean/Compiler/LCNF/ResetReuse.lean` checks layout compatibility before explicit RC insertion. Borrow inference and reset expansion affect what survives in IR. The v1 candidates stay available. The new retained-update evidence requires a nonpersistent increment, a full call, and construction with both input and result. It follows owned forwarding wrappers returning that call directly to exact `Array.push`, `Array.set` or `ByteArray.push` receiver positions. It skips ambiguous shapes. No live sample met this narrower criterion. The positive and consuming fixtures distinguish it from a rule that merely detects `inc`. Neither absence nor presence proves a runtime allocation count.

**Compiler replacement.** `Lean/Compiler/CSimpAttr.lean` stores a mapping and an equality theorem. The final environment cannot reconstruct exactly when every earlier caller was compiled. We enumerate direct IR callers of both names in visible project pairs. Corroboration also requires the caller's typed body to mention the original and omit the replacement. Inlining, adapters and erased proofs limit that test. The original typed pass remains available for reasoning about specification-level code. The path design follows [CodeQL's practice of explaining a result through intermediate steps](https://codeql.github.com/docs/writing-codeql-queries/creating-path-queries/).

**Proof measurements.** [KernelProfile.lean](LeanAudit/KernelProfile.lean) passes a fresh-name copy of each theorem to `Kernel.Environment.addDeclCore` against the imported kernel environment. It discards the returned environment. The time and [raw heartbeat](https://lean-lang.org/doc/api/Lean/Util/Heartbeats.html) deltas include call overhead and checking the signature. Divide by 1,000 to compare with user-facing heartbeats. Unlike a [fresh replay with leanchecker](https://github.com/leanprover/lean4checker), the existing dependencies are trusted. This profiler cannot certify a build. The tests include a deliberately invalid proof that the kernel must reject.

A group edge requires both a strict name prefix and a constant reference from the enclosing proof value. The closest referring ancestor wins. This partitions measured declarations once, including transitive nested helpers. Unrelated shared lemmas and helpers behind definitions may remain separate. Scope affects grouping. [Lean's trace profiler](https://lean-lang.org/doc/api/Lean/Util/Trace.html) is the right follow-up for elaboration. The [Batteries simp linter](https://leanprover-community.github.io/mathlib4_docs/Batteries/Linter/Simp.html) checks normal forms. `SimpTheorems` and `DiscrTree.getMatch` expose candidates, but a post-import query cannot recover historical local simp sets, retries or tactic costs. The loop dispatch check in 0.3.0 uses direct IR calls only.

**Graph.** [Graph.lean](LeanAudit/Graph.lean) uses Lean's fast import parser and `readModuleData` for public parts. The latter reads the serialized module without executing its initializers. Mapped data stays alive until CLI exit. The [import-graph project](https://github.com/leanprover-community/import-graph) already provides rich dependency and redundant-import tools. Here the extra comparison is between source imports and the artifact headers on disk, with an explicit coverage boundary. A topological pass finds earliest finishes and a witness chain. Reverse order gives longest remaining distance and distinct dependents by set union. Slack is the longest chain length minus the longest chain through that node. Dense transitive sets can take quadratic space. Import modifiers, content changes and version-compatible stale bodies can escape the name-set comparison.

## Verification and reproducibility

Run `lake build`, `lake test` and `python3 benchmarks/run.py --fixtures` for the portable suite. The full [driver](benchmarks/run.py) uses `--dev ~/dev` by default. It builds the same sources in an isolated RC2 directory. No Lake command runs in a testbed. The new tests exercise branch separation, changing arguments, join reachability, wrapper retention, proof rejection, grouping, graph diamonds, missing imports, cycles and the CLI gate. Both saved v1 snapshots matched in all original JSON fields, including exact finding arrays and proof metrics.

| Scope | Compiler | Definitions | Selected IR | Theorems | Errors | CLI seconds |
|---|---|---:|---:|---:|---:|---:|
| LeanSVM warm pair | 4.36 | 107 | 596 | 15 | 0 | 0.488 |
| LeanSVM optimizer, compiled only | 4.36 | — | 6,838 | — | 0 | 1.305 |
| LeanSVM fresh five | 4.36 | 259 | 1,066 | 277 | 0 | 5.655 |
| ExitGame six | 4.36 | 157 | 106 | 145 | 0 | 1.412 |
| Trjitt four | 4.37-rc2 | 493 | 1,224 | 863 | 0 | 2.403 |

Times are medians of three native CLI processes except the one-shot warm compatibility check. They include startup, import and JSON collection. Only the last three rows enable replay. Their heartbeat totals repeated exactly across the three runs. Do not add overlapping LeanSVM workloads. These measurements describe selected modules on one machine. Fixture controls establish behavior on those cases only.

The historical reports use `ExitGame` as a public alias for the verification project and its module prefix. The source checkouts observed were `VM 273b006`, `exit-game study 47883f1` and `trjitt 7a9ef50`. These identify local HEADs, not the provenance of warm artifacts. The five-module LeanSVM closure uses the kit's scratch build. ExitGame had no warm build. The six unmodified files use the scratch LeanSVM hygiene dependency, outside ExitGame's pinned Lake build. Trjitt uses an isolated copy of the five compatible artifacts plus freshly compiled `FastBitVec` and `FastByteSlab`. No source or cache was changed in those repositories. Full local reports go to `.lake/bench/`.

## Upstream plan

1. **Ship the toolchain-specific Lake package.** Keep the normal import limited to the library and commands. Run the native executable in a separate CI step with the project's artifact search path. Publish source, versioned JSON examples and a matrix for both toolchains under Apache-2.0. Gate trust findings first. Record new paths and grouped cost deltas in review output.
2. **Extend the two measured wins.** For LeanSVM, benchmark a compiled worklist and prove membership equivalence for the actual program invariants. For ExitGame, review the direct proof against the pinned dependency build. For Trjitt, measure a factored byte-write lemma across all widths. Each change should preserve signatures and axiom policy.
3. **Improve attribution before adding more rules.** Import real Lake job durations for weighted critical paths. Pair replay records with elaboration traces by module and declaration. Extend differential tests of join-argument data flow against generated code. For SARIF, require reliable declaration ranges or explicitly report module-level locations for generated workers. Avoid inventing source lines for specializations.
