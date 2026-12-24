# Lean Audit Kit

Find nested traversals, retained references and short-lived allocations in compiled Lean. Measure kernel replay by theorem or proof shape and check which source modules a build covers. Find one meaning written several times across Lake projects. The library and native CLI require only the pinned Lean toolchain. Version 0.9.0 pins Lean 4.37.1. Earlier 0.3.0–0.4.0 analyses were tested on 4.36.0 and 4.37.0-rc2.

[Design, measured results and roadmap](DESIGN_AND_RESULTS.md) · [Original rule guide and baseline](REPORT.md)

## First run

```sh
lake build
lake test
lake exe lean-audit --ns List. --json list.json Init.Data.List.Basic
lake exe lean-audit --graph . LeanAudit --artifacts .lake/build/lib/lean
python3 benchmarks/run.py --fixtures
```

The last command exercises compiled fixtures and compares two versions of a contract. It requires Python 3.10 or later. To audit another project, build the kit with the **same compiler as its artifacts**. Invoke the binary under that toolchain, with the project's library directories and dependencies in `LEAN_PATH`. Keep the matching `.ir` and `.olean.private` parts alongside the public files. Load only trusted artifacts. Importing extensions may run initializers and kernel replay has no per-theorem timeout.

```sh
export LEAN_PATH="/path/to/project/.lake/build/lib/lean"
audit=.lake/build/bin/lean-audit
"$audit" --only compiled --follow MyProject MyProject.Parser
"$audit" --only proofs --kernel --json profile.json MyProject.Spec
"$audit" --compiled --kernel --fail-on P0 --json - MyProject.Parser MyProject.Spec
"$audit" --graph /path/to/project MyProject --artifacts "$LEAN_PATH" MyProject MyProject.Cli
```

## Choosing a view

| Option | Output |
|---|---|
| Default | Ranked IR, typed algorithm and proof checks on the named modules. Includes private declarations and specializations. |
| `--only ir`, `--only algo`, `--only proofs` | Run one of those passes. |
| `--only statements` | Read statements, definitions and compiler overrides without running tactics or measuring proofs. This is the pass for a whole project. |
| `--modules-from LIBDIR[=SRCDIR]` | Select every module of a library directory that has a source and imports together with the others. Skipped modules are named on stderr. Each cause besides a second `main` is reported as an error with its count, and the exit status is 1. |
| `--jobs N` | Check theorem statements on N threads. |
| `--compiled` | Add argument paths, retained receivers and a census of direct calls to members of registered `@[csimp]` pairs. |
| `--only compiled` | Run the three compiled checks and show compiled evidence. Supports `--fail-on`. |
| `--follow MyProject` | Enable compiled evidence and include already imported helpers under this **module** prefix. Roots stay restricted to named modules. |
| `--ns Parser.` | Restrict reported roots by declaration prefix. Helpers can still contribute to a path. |
| `--kernel` | Recheck each selected theorem. JSON includes individual `kernel` samples, `kernelGroups` and `kernelClusters` ranked by raw heartbeats. Divide by 1,000 for Lean's user-facing units. |
| `--bisect-hotspots` | Enable `--kernel` and bisect the top-5 hottest theorems (`>= 50,000` raw heartbeats) by replacing each candidate definition with a fresh `opaque` declaration in RAM to identify strictly unfolded culprits (`hotspots` and `Sample.unfoldedDefs`). |
| `--mutate` | Run the in-RAM kernel mutation fuzzer over executable definitions in scope (single-site guard/arithmetic drops checked via fresh-name cone cloning in `Kernel.Environment`) and report `P1 [mutate.survivor]` findings plus `mutate` summary stats. |
| `--runtime-free`, `--runtime-free-ns PREFIX` | Enable the zero-box / zero-PAP / zero-RC IR gate over post-specialization bodies (`P0 [ir.heapBox]`, `P0 [ir.closurePap]`, `P1 [ir.rcInc]`). |
| `snapshot OUT.json MODULE ...` | Dump canonical kernel-`Expr` statement hashes, binder counts and transitive axioms for all public theorems and definitions. |
| `ratchet BASE [CUR_LIBDIR] [--implication] [MODULE ...]` | Compare current `.olean`s (or `CUR_LIBDIR`) against a baseline snapshot JSON (or `BASE_LIBDIR`), flagging `P0 [ratchet.deleted]`, `P0 [ratchet.type_changed]` and `P0 [ratchet.axiom_widened]`. |
| `--json FILE` or `--json -` | Write the full report to a file alongside console text, or emit just JSON to stdout. |
| `--fail-on P0` | Exit 3 on P0. P1 includes P0, and P2 includes all ranked findings. Without a gate findings leave the exit status unchanged. |

Exit 0 means the analysis completed. Exit 1 indicates analysis errors. Exit 2 covers argument, import or I/O failures and empty selections. CI should check the exit status even if it also reads JSON.

### Kernel reduction barriers

The default audit and `--only proofs` follow public theorem statements through project definitions, including helpers outside the selected namespace or module. Each P1 finding shows a shortest dependency path from a theorem to the barrier. The scan skips theorem proofs.

* `proof.opaque_while_in_spec` flags a non-IO executable definition that uses `Lean.Loop.forIn`. Even an ordinary `def` with `Id.run do` can reach an opaque implementation through `while` or `repeat`. Use structural recursion or a bounded fold when proofs need to compute the result.
* `proof.partial_or_extern_in_spec` flags a recursive `partial def` or an `@[extern]` opaque declaration. The kernel cannot unfold the runtime implementation. An ordinary abstract `opaque` interface alone does not trigger the rule.

These checks report dependencies. A theorem such as `0 ≤ scan xs` can still be proved by `Nat.zero_le _` without evaluating `scan`.

### Statements that say less than they seem to

These rules run in the default audit, `--only proofs` and `--only statements`. They open project predicates and read the result.

* **P0 `spec.unlocated_collision`** flags `P ∨ ∃ x y, x ≠ y ∧ H x = H y`, or a premise that denies the second half. A function into a smaller type always has such a pair, so the disjunction holds whatever `P` is and the premise is false. Name the inputs: `∃ x ∈ qs, ∃ y ∈ qs, …` over the values the statement's own objects hashed is not reported.
* **P0 `spec.false_injectivity`** flags a premise `∀ x y, f x = f y → x = y` whose domain holds more bits than its codomain. Sizes are known for words, products and records of them. Unbounded types count as larger than any word. Abstract types are skipped.
* **P1 `spec.restated_premise`** flags a conclusion whose every conjunct is a premise, part of one, or a field of a record the theorem takes.
* **P1 `spec.ignored_input`** flags quantified inputs that no part of the statement depends on, following definitions that discard an argument.
* **P1 `spec.true_conclusion`, `spec.trivial_predicate`, `spec.constant_checker`** flag a conclusion true by its form, a predicate that holds of everything and a Boolean check with one answer.
* **P1 `trust.implemented_by`, `trust.extern`** list compiler overrides that no theorem ties to the definition. **P0 `trust.csimp`** flags a rewrite whose equality proof uses an axiom besides `propext`, `Classical.choice` and `Quot.sound`.

A statement that mentions no project constant is a law of logic or arithmetic and is not reported as restated or true by form.

### Interpreting semantic checks

Run the module or namespace audit to check joint hypotheses and field usage. A `spec.vacuous_cone` finding means the kernel accepted a proof that the premises imply false. A `spec.domain_collapse` finding includes the forced equality or all-zero byte constraint. Search expands project predicates up to three times. It is bounded, so silence gives no guarantee of satisfiability or of a broad domain.

`spec.unwitnessed_premises` looks for direct applications supplying the proof arguments in a caller without propositional premises. Indirect uses can escape this scan. `spec.wallpaper` checks projections and use of bound payloads in specification and theorem terms. The zero-based suffix `field1` denotes the second argument after the constructor parameters. `spec.trivial_witness` highlights closed existential statements made entirely from elementary facts. These are prompts for review.

`spec.uninhabited_class` (P0) flags a project class assumption with no registered instances or a closed instance argument that fails synthesis without local assumptions. `spec.record_hypothesis` (P1) flags a record carrying proof fields when no definition or theorem constructs or returns that record without taking it as an argument. Both checks depend on the loaded modules. An absent instance or producer does not prove the type empty.

`spec.shape_only_coverage` (P1) counts public theorem statements that observe only a definition’s size, tag or emptiness. A single use of its value clears the warning. For top-level matches with at least three constructors, `spec.missing_ctor_branch` (P2) lists gaps when behavioral theorems exist and the statements mention some constructors. The scan follows up to two levels of predicates and abbreviations. A universal statement with no named constructors produces no branch warning.

`--mutate` tests up to 16 type-correct variants per definition and 200 overall. It follows downstream proofs in scope and skips cones larger than 512 declarations. The report lists tested definitions and oversized cones. Generated equations are regenerated when possible. A stale equation proof alone cannot kill a variant.

* `killedByKernel` counts rejection of a user proof during direct replay. A different proof might exist.
* `killedBySemanticEval` counts kernel-checked proofs of the negated statement. It is the sum of `killedByConstrainGen` (instantiated witnesses), `killedByClosedDecision` (closed computations) and `killedBySymbolic` (symbolic negation proofs). The `counterexamples` array identifies the theorem and arguments or proof method.
* `survived` counts variants for which all selected theorems checked. `semanticSurvivors` identifies the subset that used new proofs or equation handling. Equivalent variants may survive even with complete coverage.
* `inconclusive` includes the unresolved equation cases in `eqMediatedUnrefuted`. Timeouts cannot establish a kill or survival. The kill rate divides both kill counts by all tested variants.

[ConstrainGen](LeanAudit/ConstrainGen.lean) opens single-constructor records and searches for inputs that satisfy the premises and reach the changed expression. It splits Boolean alternatives and conditionals, propagates scalar bounds and fills indexed buffers. For example, a constraint on a little-endian load at offset 165 can place two nonzero bytes near the end of a 170-byte input. Byte witnesses list all nonzero offsets.

By default the search tries up to 48 assignments per theorem, expands records eight levels deep and synthesizes buffers of up to 2,048 elements. The first three closed decisions per variant can use up to 11.5 million raw kernel heartbeats each. Later closed decisions get up to 500,000 each. Library callers can adjust these limits in `LeanAudit.Mutate.Options`. Arithmetic hints can miss wraparound cases. Unsupported predicates and exhausted search may leave a variant inconclusive. Every reported witness must pass the original premises in the kernel, including those omitted from search.

### Comparing contracts

```sh
"$audit" snapshot base.json MyProject.Spec
# After rebuilding the current version
"$audit" ratchet base.json --implication --fail-on P0 MyProject.Spec
"$audit" ratchet old/lib/lean new/lib/lean --implication MyProject.Spec
```

Snapshots preserve the statement and the definitions of reachable project predicates. Negative occurrences contribute to `negConeHashes`, positive occurrences to `posConeHashes`, and equality and equivalence contribute to both. Unchanged statements can trigger `ratchet.premise_def_changed` or `ratchet.post_def_changed`. Old snapshots without these fields use the printed statement for migration. Refresh them to enable predicate comparison.

With `--implication`, the comparator accepts definitional equality and reports `INFO [ratchet.strengthened]` when it proves current implies baseline and cannot prove the reverse. All other changes receive a conservative `ratchet.weakened` review flag, including inconclusive search and equivalence proved in both directions. This gate cannot establish strict logical inequivalence from a timeout. Other referenced constants use the current environment. Deletions and newly introduced axioms remain separate P0s.

### Reading a timing bisect

The profiler tests up to 64 transitive project definitions per hot proof. `hbOpaque` measures the attempted opaque replay. `strictlyRequired` records a type-checking failure after dependent definitions and lemma signatures have been lifted. For those cases the comparison uses a successful replay with a proof argument abstracted, or the entire proof as an upper bound. Check `comparison` and `hbComparison` before attributing a cost. `deltaHeartbeats` is the nonnegative saving from the original replay. Several candidates can affect the same proof argument, so their deltas overlap. `skipped` records unsuccessful setups and resource limits.

The runtime-free check follows direct calls and reports a shortest path to each flagged instruction. Use `@[runtime_free]` on selected definitions or `--runtime-free-ns` to check a namespace. Dynamic calls are reported at their call sites. Unknown external implementations can hide allocations.

### Nested work and ownership in 0.3.0

All executable-code views include `costs`. The analyzer follows available direct calls across imports, including compiler specializations, even without `--follow`. That flag controls the separate `compiled` evidence. Use a narrow declaration prefix to inspect one worker.

```sh
"$audit" --only algo --ns LeanSVM.Compiler.emitParallelLocMovesLoop LeanSVM.Compiler.CodeGen
```

The scheduler yields `emitParallelLocMovesLoop → findIdx? → any` with `inputs = [[1], [2], [2]]`. Its first argument controls the outer loop. Its second supplies both scans. If all three trip counts scale linearly in N, this suggests **O(N³)** work. The analysis finds the same shape in user-defined recursion without knowing any operation names. It also handles nested join points and work done while recursion unwinds.

* Each `costs` entry includes a root, call path, degree, possible input slots per level and a `feedback` flag. A returned value flowing into the next iteration's guard may indicate a scan that resumes where it stopped. Check those paths for amortization. Fixed bounds, early exits, related input sizes and branching recursion can invalidate the degree estimate.
* Text shows up to 40 paths. JSON includes all retained witnesses. Costs are review evidence and do not trigger severity gates. The typed `algo.*` rules remain available for source-level idioms and duplicate work.
* `ir.sharing` identifies a nonpersistent increment by variable and function-local IR node. It follows ownership across jump parameters and requires agreement at merges. `Unique` describes a local reference in the model. External aliases and tagged values can change runtime behavior.
* `ir.deforest` marks projection and release of a fresh aggregate in a loop. `ir.liveCapture` names still-live reference captures and reports visible storage or return of the closure. `ir.tailModuloCons` identifies a recursive result passed directly into a returned constructor. `ir.evalTactic` highlights direct tactic dispatch inside a loop.
* `--kernel` ranks proof families and also clusters samples by module and proof head. Look for expensive clusters of `decide`, `refl`, equality transport or a shared lemma. These are two views of the same heartbeats. A proof head does not identify the reduction that consumed them.

### Checking compiler rewrites and unused fields

The default audit, `--compiled` and `--only compiled` put these checks in the ranked `findings` array. Load the modules declaring the rewrites as well as the consumers you want to check.

* **P0 `compiled.csimp_missed_caller`** identifies a full or partial application of the original in emitted IR, including specialized calls. Check import order and deliberate fallbacks. The final environment shows the rewrite, but cannot tell when it became available. Recursive calls, the original's own adapters and the replacement's own code are excluded.
* **P1 `compiled.unwired_fast_def`** gives the equality proofs, the definition with callers and the sibling without callers. The search covers the loaded project, ignoring self-calls, `main` and `Test` or `Tests` scopes. Inlining or external callers can hide uses. Benchmark before choosing a direction. Lean requires a point-free equality for `@[csimp]`, so use function extensionality first for a pointwise theorem.
* **P1 `ir.dead_field_alloc`** identifies a caller using only projections of a result whose producer does independent work for an unused field. Indices refer to zero-based object slots in IR. The check follows jump arguments and suppresses a report if any reachable arm uses the whole result. It also runs under `--only ir`.

### Reading compiled argument paths

`outer#3 → helper#2 → walk#2` means the third IR argument of `outer` flows unchanged to the second formal of `helper`, then to a formal that recurses on its list tail. Positions start at one and count erased arguments. A recursive continuation in `outer` takes that same value. Check branch feasibility and input sizes before assigning an asymptotic bound. In JSON each step includes the module that contributed the IR body. `retained` records require both original and updated values in a common constructor. The `rewrites` census separates direct callers from the smaller set of `corroborated` typed-to-IR changes.

### Source and artifact inventory

`--graph DIR FAMILY [--artifacts LIBDIR] [ENTRY ...]` is a separate mode. It reads Lean import headers under `DIR/FAMILY` plus `DIR/FAMILY.lean`. Entries default to the umbrella module. Only imports in that module family contribute edges. A module outside this closure may be a separate executable or test. Slack and the longest chain count modules at unit cost. A zero-slack module lies on a longest path. `dependents` excludes the module itself.

Optional artifact comparison covers the whole family, including sources outside the entry closure. It compares sets of local import names. A matching set cannot certify freshness. Missing reachable source imports or unreadable artifacts produce a partial report and exit 1. Gaps in a partial build, orphaned artifacts and changed import sets are inventory data. Cycles in the selected closure and unknown entries produce exit 2.

## Library

```lean
import LeanAudit

namespace Example
def keep (xs : Array Nat) (x : Nat) := (xs.push x, xs)
def snoc (xs : List Nat) (x : Nat) := xs ++ [x]
theorem echo (P : Prop) : P → P := fun h => h
end Example

#audit_fbip Example.keep
#audit_algo Example.snoc
#audit_proofs Example.echo
#audit_ns "Example."
```

Use `LeanAudit.audit` in `MetaM` with a `Scope`, optional `Mode`, `ProofHealth.Limits` and `AuditOptions`. Compiled paths require imported module roots. `Graph.scan` runs in IO. The tests and benchmark fixtures are outside the library's import graph. The fixture containing a custom axiom is deliberate.

### Reproducing the study

`python3 benchmarks/run.py --dev ~/dev` expects the three source trees and warm artifacts described in the [study](DESIGN_AND_RESULTS.md). Use `--vm-root` and `--exit-root` to disambiguate projects with multiple checkouts. It uses the kit's own build and output directories, including a separate RC2 build, and updates `benchmarks/results/`. The driver compares coverage, proofs and original diagnostic sites (normalizing loop labels and closure categories) with the original snapshots. The synthetic controls have zero unexpected findings or cost paths on the cases checked by `lake test` and the compiled fixtures. Different project revisions can change those results. Use `--fixtures` for a portable smoke test.
