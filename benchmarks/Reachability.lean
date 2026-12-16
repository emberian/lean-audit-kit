import LeanSVM.Compiler.Optimize
import Lean.Util.Heartbeats

open LeanSVM.Compiler

private def chain (n : Nat) : List Func :=
  (List.range n).map fun i =>
    let calls := if i+1 < n then #[Stmt.call none (toString (i+1)) #[]] else #[]
    { name := toString i, labelPrefix := toString i, params := #[], isEntry := false,
      blocks := #[{ id := 0, stmts := calls }] }

/-- Experiment for unique labels. This compares reachable sets on these
inputs. It does not implement LeanSVM's list ordering or its proofs. -/
private def worklist (fs : List Func) : List String := Id.run do
  let index := fs.foldl (fun (m : Std.HashMap String Func) f => m.insert f.labelPrefix f) {}
  let mut q := ["0"]
  let mut seen : Std.HashSet String := {}
  while let s :: rest := q do
    q := rest
    if seen.contains s then continue
    seen := seen.insert s
    if let some f := index[s]? then q := f.calledLabels ++ q
  return seen.toList

@[noinline] private def sample (fs : List Func) (alt : Bool) : IO (List String × Nat × Nat) := do
  let start ← IO.monoNanosNow
  let before ← IO.getNumHeartbeats
  let xs := if alt then worklist fs else expandReachableLabels fs fs.length ["0"]
  let after ← IO.getNumHeartbeats
  let finish ← IO.monoNanosNow
  return (xs, after - before, finish - start)

def main : IO Unit := do
  IO.println "helpers,order,algorithm,rawHeartbeats,nanos"
  for n in [16,32,64,128] do
    let fs := chain n
    let expected := (fs.map (·.labelPrefix)).mergeSort
    for (order, input) in [("forward",fs), ("reverse",fs.reverse)] do
      for alt in [false,true] do
        for _ in [:3] do
          let (xs,h,t) ← sample input alt
          unless xs.mergeSort == expected do throw (IO.userError "wrong reachability")
          IO.println s!"{n},{order},{if alt then "worklist" else "original"},{h},{t}"
