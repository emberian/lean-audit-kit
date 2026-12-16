import LeanAudit.Common
import Lean.Elab.ParseImportsFast

open Lean System

namespace LeanAudit.Graph

abbrev Imports := Std.HashMap Name (Array Name)

structure Node where
  name : Name
  imports : Array Name
  /-- Other modules in the chosen closure transitively importing this one. -/
  dependents : Nat
  /-- Extra unit-cost stages available before this node delays completion. -/
  slack : Nat
  deriving Inhabited, ToJson

structure Shape where
  nodes : Array Node
  longestChain : Array Name
  outside : Array Name
  outsideTips : Array Name
  missing : Array Name
  deriving Inhabited, ToJson

private def sorted (s : NameSet) := s.toArray.qsort Name.lt

private def closure (g : Imports) (roots : Array Name) : NameSet := Id.run do
  let mut todo := roots.toList
  let mut seen : NameSet := {}
  while let n :: rest := todo do
    todo := rest
    if seen.contains n then continue
    seen := seen.insert n
    todo := (g.getD n #[]).toList ++ todo
  return seen

/-- Unit weight per module. Kahn order gives earliest finishes, the reverse
order gives longest suffixes and distinct downstream recompilation counts. -/
def analyze (g : Imports) (roots : Array Name) : Except String Shape := do
  for n in roots do
    unless g.contains n do throw s!"entry module not found: {n}"
  let reached := sorted (closure g roots)
  let missing := reached.filter (!g.contains ·)
  let active := reached.filter g.contains
  let outside := (g.keys.toArray.filter fun n => !reached.contains n).qsort Name.lt
  let mut used : NameSet := {}
  for ns in g.values do for n in ns do used := used.insert n
  let outsideTips := outside.filter (!used.contains ·)
  let mut rev : Imports := {}
  let mut counts : Std.HashMap Name Nat := {}
  let mut order := #[]
  for n in active do
    let deps := g[n]!.filter g.contains
    counts := counts.insert n deps.size
    if deps.isEmpty then order := order.push n
    for d in deps do rev := rev.insert d ((rev.getD d #[]).push n)
  let mut finish : Std.HashMap Name Nat := {}
  let mut pred : Std.HashMap Name Name := {}
  let mut last := Name.anonymous
  let mut span := 0
  let mut i := 0
  while i < order.size do
    let n := order[i]!
    i := i+1
    let t := finish.getD n 1
    if t > span then
      last := n
      span := t
    for parent in rev.getD n #[] do
      if t+1 > finish.getD parent 1 then
        finish := finish.insert parent (t+1)
        pred := pred.insert parent n
      let k := counts[parent]! - 1
      counts := counts.insert parent k
      if k == 0 then order := order.push parent
  if order.size < active.size then
    throw s!"import cycle blocks {active.filter (fun n => counts[n]! > 0)}"
  let mut chain := #[]
  while !last.isAnonymous do
    chain := chain.push last
    last := pred.getD last .anonymous
  let mut depth : Std.HashMap Name Nat := {}
  let mut clients : Std.HashMap Name NameSet := {}
  let mut nodes := #[]
  for n in order.reverse do
    let mut above := 0
    let mut users : NameSet := {}
    for p in rev.getD n #[] do
      above := max above depth[p]!
      users := clients[p]!.foldl (fun acc k => acc.insert k) (users.insert p)
    clients := clients.insert n users
    depth := depth.insert n (above+1)
    nodes := nodes.push (Node.mk n g[n]! users.size (span - (finish.getD n 1 + above)))
  nodes := nodes.qsort fun a b =>
    if a.dependents == b.dependents then Name.lt a.name b.name else a.dependents > b.dependents
  return { nodes, longestChain := chain.reverse, outside, outsideTips, missing }

structure Drift where
  name : Name
  sourceOnlyImports : Array Name
  artifactOnlyImports : Array Name
  deriving Inhabited, ToJson

structure Inventory where
  readable : Nat
  absent : Array Name
  orphaned : Array Name
  drift : Array Drift
  unreadable : Array (Name × String)
  deriving Inhabited, ToJson

structure Report where
  leanVersion : String := Lean.versionString
  family : Name
  entries : Array Name
  source : Shape
  artifacts : Option Inventory
  deriving Inhabited, ToJson

private def files (dir : FilePath) (family : Name) (ext : String) : IO (Array (Name × FilePath)) := do
  unless ← dir.isDir do throw <| .userError s!"missing directory: {dir}"
  let stem := family.components.foldl (fun p c => p / c.toString) dir
  let mut paths ← if ← stem.isDir then stem.walkDir else pure #[]
  let top := stem.withExtension ext
  if ← top.pathExists then paths := paths.push top
  let mut out := #[]
  for p in paths do
    if p.extension == some ext then
      let name ← moduleNameOfFileName p dir
      out := out.push (name, p)
  return out.qsort (fun a b => Name.lt a.1 b.1)

private def localImports (family : Name) (imports : Array Import) : Array Name :=
  sorted <| imports.foldl (fun s i =>
    if family.isPrefixOf i.module then s.insert i.module else s) {}

private def inventory (dir : FilePath) (family : Name) (g : Imports) : IO Inventory := do
  let mut present : NameSet := {}
  let mut drift := #[]
  let mut unreadable := #[]
  for (n, file) in ← files dir family "olean" do
    present := present.insert n
    try
      -- Read one public module part without running any module initializer.
      -- Keep compacted regions alive until the CLI exits.
      let (data, _) ← readModuleData file
      let built := localImports family data.imports
      if let some src := g[n]? then
        if src != built then
          drift := drift.push (Drift.mk n (src.filter (!built.contains ·)) (built.filter (!src.contains ·)))
    catch e => unreadable := unreadable.push (n,e.toString)
  let absent := (g.keys.toArray.filter (!present.contains ·)).qsort Name.lt
  let orphaned := (sorted present).filter (!g.contains ·)
  return { readable := present.size - unreadable.size, absent, orphaned, drift, unreadable }

def scan (dir : FilePath) (family : Name) (entries : Array Name)
    (artifacts : Option FilePath := none) : IO Report := do
  let mut g : Imports := {}
  for (n, file) in ← files dir family "lean" do
    let header ← parseImports' (← IO.FS.readFile file) file.toString
    g := g.insert n (localImports family header.imports)
  let entries := if entries.isEmpty then #[family] else entries
  let source ← IO.ofExcept (analyze g entries)
  let artifacts ← artifacts.mapM fun root => inventory root family g
  return { family, entries, source, artifacts }

def Report.text (r : Report) : String := Id.run do
  let s := r.source
  let mut ls := #[s!"{r.family} | {s.nodes.size} reachable | {s.outside.size} outside | {s.missing.size} missing"]
  ls := ls.push s!"Longest local chain ({s.longestChain.size} modules)  {String.intercalate " → " (s.longestChain.toList.map toString)}"
  if !s.missing.isEmpty then ls := ls.push s!"Missing imports  {s.missing}"
  if !s.outsideTips.isEmpty then ls := ls.push s!"Outside tips  {s.outsideTips}"
  for n in s.nodes[:5] do ls := ls.push s!"{n.name}  {n.dependents} dependents, slack {n.slack}"
  if let some a := r.artifacts then
    ls := ls.push s!"Artifacts | {a.readable} readable | {a.unreadable.size} unreadable | {a.absent.size} absent | {a.orphaned.size} without source | {a.drift.size} changed import sets"
    for (n,err) in a.unreadable[:2] do ls := ls.push s!"{n}  {err}"
  return String.intercalate "\n" ls.toList

end LeanAudit.Graph
