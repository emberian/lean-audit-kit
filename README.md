# Lean Audit Kit

Find nested traversals, retained references and short-lived allocations in compiled Lean. Measure kernel replay by theorem or proof shape and check which source modules a build covers. Find one meaning written several times across Lake projects. The library and native CLI require only the pinned Lean toolchain. Version 0.4.0 pins Lean 4.37.0-rc2; the 0.3.0 analyses were also tested on 4.36.0.

[Design, measured results and roadmap](DESIGN_AND_RESULTS.md) · [Original rule guide and baseline](REPORT.md)

## First run

```sh
lake build
lake test
lake exe lean-audit --ns List. --json list.json Init.Data.List.Basic
lake exe lean-audit --graph . LeanAudit --artifacts .lake/build/lib/lean
python3 benchmarks/run.py --fixtures
```

The last command is an optional integration test with two small compiled modules. It requires Python 3.10 or later. To audit another project, build the kit with the **same compiler as its artifacts**. Invoke the binary under that toolchain, with the project's library directories and dependencies in `LEAN_PATH`. Keep the matching `.ir` and `.olean.private` parts alongside the public files. Load only trusted artifacts. Importing extensions may run initializers and kernel replay has no per-theorem timeout.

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
| `--compiled` | Add argument paths, retained receivers and a census of direct calls to members of registered `@[csimp]` pairs. |
| `--only compiled` | Just the compiled evidence. Useful on large specializations. No severity gate. |
| `--follow MyProject` | Enable compiled evidence and include already imported helpers under this **module** prefix. Roots stay restricted to named modules. |
| `--ns Parser.` | Restrict reported roots by declaration prefix. Helpers can still contribute to a path. |
| `--kernel` | Recheck each selected theorem. JSON includes individual `kernel` samples, `kernelGroups` and `kernelClusters` ranked by raw heartbeats. Divide by 1,000 for Lean's user-facing units. |
| `--json FILE` or `--json -` | Write the full report to a file alongside console text, or emit just JSON to stdout. |
| `--fail-on P0` | Exit 3 on P0. P1 includes P0, and P2 includes all ranked findings. Without a gate findings leave the exit status unchanged. |

Exit 0 means the analysis completed. Exit 1 indicates analysis errors. Exit 2 covers argument, import or I/O failures and empty selections. CI should check the exit status even if it also reads JSON.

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

`python3 benchmarks/run.py --dev ~/dev` expects the three source trees and warm artifacts described in the [study](DESIGN_AND_RESULTS.md). It uses the kit's own build and output directories, including a separate RC2 build, and updates `benchmarks/results/`. The driver compares coverage, proofs and original diagnostic sites (normalizing loop labels and closure categories) with the original snapshots. The synthetic controls have zero unexpected findings or cost paths on the cases checked by `lake test` and the compiled fixtures. Different project revisions can change those results. Use `--fixtures` for a portable smoke test.
