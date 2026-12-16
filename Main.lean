import LeanAudit

open Lean LeanAudit

private def usage := "Usage: lean-audit [--ns Namespace.] [--only proofs|ir|algo|compiled] [--compiled] [--follow PREFIX] [--kernel] [--fail-on P0|P1|P2] [--json FILE|-] MODULE ...\n       lean-audit --graph DIR FAMILY [--artifacts DIR] [--json FILE|-] [ENTRY ...]\nSearches LEAN_PATH. Only load trusted Lean modules."

private structure Args where
  scope : Scope := {}
  graph : Option (System.FilePath × Name) := none
  artifacts : Option System.FilePath := none
  mode : Mode := .all
  opts : AuditOptions := {}
  gate : Option Severity := none
  json : Option String := none

private def parse (args : List String) (a : Args := {}) : Except String Args := do
  match args with
  | [] =>
    if a.graph.isSome then
      if a.mode != .all || a.opts.kernel || a.opts.compiled || !a.scope.ns.isAnonymous || a.gate.isSome then
        throw "graph mode accepts only entries, --artifacts and --json"
      return a
    if a.artifacts.isSome then throw "--artifacts requires --graph"
    if a.scope.modules.isEmpty then throw "supply at least one module"
    if a.opts.kernel && a.mode != .proofs && a.mode != .all then throw "--kernel requires proof analysis"
    if a.mode == .compiled && a.gate.isSome then throw "--fail-on requires a severity-ranked pass"
    if a.opts.compiled && a.mode != .fbip && a.mode != .all && a.mode != .compiled then throw "--compiled requires IR analysis"
    return a
  | "--graph" :: dir :: family :: rest =>
    if dir.startsWith "-" || family.startsWith "-" || a.graph.isSome ||
        family.isEmpty || family.contains "/" || family.contains ".." || family == "." then
      throw "expected one directory and module family"
    parse rest {a with graph := some (dir, family.toName)}
  | "--artifacts" :: dir :: rest =>
    if dir.startsWith "-" || a.artifacts.isSome then throw "expected one artifact directory"
    parse rest {a with artifacts := some dir}
  | "--kernel" :: rest => parse rest {a with opts.kernel := true}
  | "--compiled" :: rest => parse rest {a with opts.compiled := true}
  | "--follow" :: pre :: rest =>
    if pre.startsWith "-" || (namespaceName pre).isAnonymous || a.opts.follow.isSome then throw "expected one module prefix"
    parse rest {a with opts := {a.opts with compiled := true, follow := some (namespaceName pre)}}
  | "--only" :: pass :: rest =>
    if a.mode != .all then throw "expected one pass"
    let mode ← match pass with
      | "proofs" => pure Mode.proofs
      | "compiled" => pure Mode.compiled
      | "ir" => pure Mode.fbip
      | "algo" => pure Mode.algo
      | _ => throw "expected proofs, ir, algo or compiled"
    parse rest {a with mode}
  | "--fail-on" :: threshold :: rest =>
    if a.gate.isSome then throw "expected one severity"
    let gate ← match threshold with
      | "P0" => pure Severity.P0
      | "P1" => pure Severity.P1
      | "P2" => pure Severity.P2
      | _ => throw "expected P0, P1 or P2"
    parse rest {a with gate := some gate}
  | "--json" :: file :: rest =>
    if file.startsWith "--" || a.json.isSome then throw "expected one JSON destination"
    parse rest { a with json := some file }
  | "--ns" :: ns :: rest =>
    if ns.startsWith "--" || (namespaceName ns).isAnonymous || !a.scope.ns.isAnonymous then throw "expected one namespace"
    parse rest { a with scope.ns := namespaceName ns }
  | m :: rest =>
    if m.startsWith "-" then throw s!"unknown or incomplete option {m}"
    let modules := a.scope.modules
    let n := m.toName
    parse rest { a with scope.modules := if modules.contains n then modules else modules.push n }

private def output [ToJson α] (dest? : Option String) (r : α) (summary : Unit → String) : IO Unit := do
    if dest? != some "-" then IO.println (summary ())
    if let some dest := dest? then
      let data := (toJson r).compress
      if dest == "-" then IO.println data else IO.FS.writeFile dest (data ++ "\n")

unsafe def main (args : List String) : IO UInt32 := do
  if args.contains "--help" then IO.println usage; return 0
  let parsed := parse args
  if let .error reason := parsed then
    IO.eprintln s!"{reason}\n{usage}"
    return 2
  let .ok a := parsed | return 2
  try
    if let some (dir, family) := a.graph then
      let g ← Graph.scan dir family a.scope.modules a.artifacts
      output a.json g (fun _ => g.text)
      if !g.source.missing.isEmpty || g.artifacts.any (!·.unreadable.isEmpty) then return 1
      return 0
    initSearchPath (← findSysroot)
    enableInitializersExecution
    let imports := a.scope.modules.map fun m => ({ module := m } : Import)
    let env ← importModules imports {} (loadExts := true)
    let ctx : Core.Context := { fileName := "<lean-audit>", fileMap := default, maxRecDepth := 8192, maxHeartbeats := 0 }
    let (r, _) ← (Meta.MetaM.run' (audit a.scope a.mode {} a.opts)).toIO ctx { env }
    output a.json r (fun _ => r.text)
    if r.definitions + r.proofs.size + r.irBodies == 0 then
      IO.eprintln "No matching bodies in the selected modules."
      return 2
    if !r.errors.isEmpty then return 1
    if a.gate.any (fun level => r.findings.any (fun f => compare f.severity level != .gt)) then return 3
    return 0
  catch e =>
    IO.eprintln s!"lean-audit: {e}"
    return 2
