import LeanAudit
import LeanAudit.TwinsReport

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

private def twinsUsage := "Usage: lean-audit twins-db OUT.json [--scope PREFIX]... [--modules-from LIBDIR[=SRCDIR]]... [MODULE ...]\n       lean-audit twins OUT.md [--json FILE] [--expect FILE] [--top N] [--baseline REPORT.json [--fail-on-new]] DB.json ..."

/-- Module names of every `.olean` under a library directory whose source
still exists. Lake leaves the artifacts of moved or deleted sources in
place; scanning them would report each move as a twin. The source root is
the package directory four levels above `.lake/build/lib/lean`, unless given
as `LIBDIR=SRCDIR`. -/
private partial def modulesUnder (spec : String) : IO (Array Name × Array Name) := do
  let (root, src) := match spec.splitOn "=" with
    | [l, s] => ((l : System.FilePath), (s : System.FilePath))
    | _ => ((spec : System.FilePath), ((spec : System.FilePath) / ".." / ".." / ".." / ".."))
  let mut out := #[]
  let mut orphans := #[]
  for p in ← root.walkDir do
    if p.extension != some "olean" then continue
    let rel := (p.withExtension "").toString.drop (root.toString.length + 1)
    let m := (String.intercalate "." ((rel.toString.splitOn "/").filter (!·.isEmpty))).toName
    if ← (src / (rel.toString ++ ".lean")).pathExists then out := out.push m
    else orphans := orphans.push m
  return (out.qsort Name.lt, orphans.qsort Name.lt)

/-- Choose modules that import together. Visit the closure deps-first; a
module is skipped when its artifact (or an import's) is missing, or when it
declares a constant an earlier module already declares (executable roots each
define `main`; separately realized auxiliary lemmas clash too). Importers of a
skipped module are skipped. Returns kept modules and skipped ones with reasons. -/
private def realized (n : Name) : Bool :=
  n.isInternalDetail || match n with
    | .str _ s => s.startsWith "congr" || s.startsWith "eq_" || s.endsWith "_eq" ||
        ["eq_def", "eq_unfold", "induct", "fun_cases", "else_eq", "mutual_induct"].contains s
    | _ => true

private partial def importable (mods : Array Name) :
    IO (Array Name × Array (Name × String) × Std.HashMap Name (Array Name)) := do
  let info ← IO.mkRef ({} : Std.HashMap Name (Option (Array Name × Array Name)))
  let order ← IO.mkRef (#[] : Array Name)
  let rec visit (m : Name) : IO Unit := do
    if (← info.get).contains m then return
    info.modify (·.insert m none)
    if Twins.coreModule m then
      info.modify (·.insert m (some (#[], #[]))); order.modify (·.push m); return
    try
      let f ← findOLean m
      if !(← f.pathExists) then return
      let (data, _) ← readModuleData f
      let imps := data.imports.map (·.module)
      for i in imps do visit i
      info.modify (·.insert m (some (imps, data.constNames)))
      order.modify (·.push m)
    catch _ => return
  for m in mods do visit m
  let info ← info.get
  let mut bad : Std.HashMap Name String := {}
  let mut owner : Std.HashMap Name Name := {}
  for m in ← order.get do
    let some (some (imps, names)) := info[m]? | continue
    if let some i := imps.find? fun i => bad.contains i || (info[i]?.map Option.isNone).getD true then
      bad := bad.insert m s!"imports {i}"; continue
    -- Auxiliary equations are realized on demand in several modules; the
    -- importer tolerates most of those, so leave them to the retry below.
    if let some n := names.find? fun n => !realized n && owner.contains n then
      bad := bad.insert m s!"declares {n} as {owner[n]!} does"; continue
    for n in names do owner := owner.insert n m
  let mut keep := #[]
  let mut skipped := #[]
  for m in mods do
    match info[m]? with
    | some (some _) =>
      if let some why := bad[m]? then skipped := skipped.push (m, why) else keep := keep.push m
    | _ => skipped := skipped.push (m, "artifact missing")
  let imports := info.fold (fun (m : Std.HashMap Name (Array Name)) k v =>
    match v with | some (imps, _) => m.insert k imps | none => m) {}
  return (keep, skipped, imports)

/-- Every module of `mods` whose import closure contains `bad`. -/
private partial def importersOf (imports : Std.HashMap Name (Array Name)) (mods : Array Name) (bad : Name) :
    Array Name := Id.run do
  let mut memo : Std.HashMap Name Bool := {}
  let mut out := #[]
  for m in mods do
    let mut stack := [m]
    let mut seen : NameSet := {}
    let mut hit := false
    while let x :: rest := stack do
      stack := rest
      if x == bad then hit := true; break
      if seen.contains x then continue
      seen := seen.insert x
      if let some b := memo[x]? then
        if b then hit := true; break
        continue
      stack := (imports.getD x #[]).toList ++ stack
    memo := memo.insert m hit
    if hit then out := out.push m
  return out

private unsafe def twinsDb (args : List String) : IO UInt32 := do
  let out :: rest := args | IO.eprintln twinsUsage; return 2
  let mut scope : Array Name := #[]
  let mut mods : Array Name := #[]
  let mut orphans : Array Name := #[]
  let mut rest := rest
  while true do
    match rest with
    | "--scope" :: p :: r => scope := scope.push p.toName; rest := r
    | "--modules-from" :: d :: r =>
      let (found, gone) ← modulesUnder d
      mods := mods ++ found
      orphans := orphans ++ gone
      rest := r
    | m :: r =>
      if m.startsWith "-" then IO.eprintln twinsUsage; return 2
      mods := mods.push m.toName; rest := r
    | [] => break
  if mods.isEmpty then IO.eprintln twinsUsage; return 2
  initSearchPath (← findSysroot)
  let (kept, skips, imports) ← importable mods
  for (m, why) in skips do IO.eprintln s!"skipped {m}: {why}"
  mods := kept
  -- Executable roots each define `main`, and stale artifacts may clash.
  -- Drop the module an import failure names and try again.
  let mut env? : Option Environment := none
  let mut dropped : Array Name := #[]
  while env?.isNone do
    try
      enableInitializersExecution
      env? := some (← importModules (mods.map fun m => ({ module := m } : Import)) {} (loadExts := true))
    catch e =>
      let msg := toString e
      let some m := ((msg.splitOn "import ")[1]?).bind (fun t => (t.splitOn " failed")[0]?) | throw e
      let gone := importersOf imports mods m.toName
      if gone.isEmpty || dropped.size > 400 then throw e
      dropped := dropped ++ gone
      mods := mods.filter (!gone.contains ·)
      IO.eprintln s!"dropped {gone.toList}: {msg}"
  let some env := env? | return 2
  -- Without --scope, record exactly the modules asked for; imports only hash.
  let asked := mods.foldl (·.insert ·) ({} : NameSet)
  let select := fun (m : Name) => if scope.isEmpty then asked.contains m
    else scope.any fun p => (toString m).startsWith (toString p)
  let mut db := Twins.scan env select
  -- A module that clashed only with a sibling (executable roots each define
  -- `main`) is scanned alone, in a child process so its environment's
  -- memory is returned before the next one.
  let mut skipped := #[]
  let self ← IO.appPath
  for (m, why) in skips do
    if !why.startsWith "declares" then skipped := skipped.push m; continue
    let tmp := s!"{out}.{m}.part"
    let child ← IO.Process.output { cmd := self.toString, args := #["twins-db", tmp, toString m] }
    let mut part? : Option Twins.Db := none
    if child.exitCode == 0 then
      if let .ok d := Json.parse (← IO.FS.readFile tmp) >>= fromJson? then part? := some d
    if (← System.FilePath.pathExists tmp) then IO.FS.removeFile tmp
    match part? with
    | some part => db := { db with modules := db.modules ++ part.modules, entries := db.entries ++ part.entries }
    | none => skipped := skipped.push m
  db := { db with skipped := skipped ++ dropped, orphans }
  if !orphans.isEmpty then IO.eprintln s!"ignored {orphans.size} artifacts without a source: {orphans.toList.take 30}"
  IO.FS.writeFile out ((toJson db).compress ++ "\n")
  IO.println s!"{db.entries.size} declarations from {db.modules.size} modules -> {out}"
  return 0

private def twinsReport (args : List String) : IO UInt32 := do
  let out :: rest := args | IO.eprintln twinsUsage; return 2
  let mut json : Option String := none
  let mut expect : Option String := none
  let mut top := 40
  let mut baseline : Option String := none
  let mut failNew := false
  let mut dbs : Array String := #[]
  let mut rest := rest
  while true do
    match rest with
    | "--json" :: f :: r => json := some f; rest := r
    | "--expect" :: f :: r => expect := some f; rest := r
    | "--top" :: n :: r => top := n.toNat!; rest := r
    | "--baseline" :: f :: r => baseline := some f; rest := r
    | "--fail-on-new" :: r => failNew := true; rest := r
    | f :: r =>
      if f.startsWith "-" then IO.eprintln twinsUsage; return 2
      dbs := dbs.push f; rest := r
    | [] => break
  if dbs.isEmpty then IO.eprintln twinsUsage; return 2
  let es ← Twins.load dbs
  let r := Twins.report es dbs
  let mut changed := 0
  if let some b := baseline then
    let base : Twins.Report ← IO.ofExcept (Json.parse (← IO.FS.readFile b) >>= fromJson?)
    let cs := Twins.accrual base r
    changed := cs.size
    IO.FS.writeFile out (Twins.changesMarkdown cs b ++ "\n")
    IO.println s!"{(cs.filter (·.status == "new")).size} new and {(cs.filter (·.status == "grown")).size} grown clusters since {b} -> {out}"
  else IO.FS.writeFile out (r.markdown top ++ "\n")
  if let some f := json then IO.FS.writeFile f ((toJson r).compress ++ "\n")
  let counts := ["restated", "skeleton", "exact", "near", "affinity", "homonym", "statement"].map fun c =>
    s!"{c} {(r.findings.filter (·.cls == c)).size}"
  IO.println s!"{es.size} declarations | {String.intercalate " | " counts} -> {out}"
  if let some f := expect then
    let missing := Twins.check r (← IO.FS.readFile f)
    for m in missing do IO.eprintln s!"NOT FLAGGED: {m}"
    if !missing.isEmpty then return 3
    IO.println s!"all expectations in {f} flagged"
  if failNew && changed > 0 then return 4
  return 0

unsafe def main (args : List String) : IO UInt32 := do
  if args.contains "--help" then IO.println usage; IO.println twinsUsage; return 0
  try
    match args with
    | "twins-db" :: rest => return ← twinsDb rest
    | "twins" :: rest => return ← twinsReport rest
    | _ => pure ()
  catch e =>
    IO.eprintln s!"lean-audit: {e}"
    return 2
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
