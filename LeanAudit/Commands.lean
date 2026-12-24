import LeanAudit.Cost
import LeanAudit.Compiled
import LeanAudit.KernelProfile
import LeanAudit.AlgoPathology
import LeanAudit.ProofHealth
import LeanAudit.Statements
import LeanAudit.Mutate

open Lean Meta Elab Command

namespace LeanAudit

structure Scope where
  modules : Array Name := #[]
  ns : Name := .anonymous
  only : Option Name := none
  deriving Inhabited, ToJson

def Scope.accepts (s : Scope) (n : Name) : Bool :=
  s.only.all (· == n) && (s.ns.isPrefixOf n || s.ns.isPrefixOf (privateToUserName n))

structure Report where
  scope : Scope
  leanVersion : String := Lean.versionString
  limits : ProofHealth.Limits := {}
  definitions : Nat := 0
  irBodies : Nat := 0
  proofs : Array ProofHealth.Record := #[]
  findings : Findings := #[]
  errors : Array String := #[]
  kernel : Array KernelProfile.Sample := #[]
  kernelClusters : Array KernelProfile.Cluster := #[]
  kernelGroups : Array KernelProfile.Group := #[]
  hotspots : Array KernelProfile.HotspotBisect := #[]
  costs : Array Cost.Estimate := #[]
  compiled : Option Compiled.Evidence := none
  mutate : Option Mutate.MutateReport := none
  deriving Inhabited, ToJson

def Report.text (r : Report) : String := Id.run do
  let mut lines := #[s!"Lean {r.leanVersion} | {r.definitions} definitions | {r.irBodies} IR bodies | {r.proofs.size} theorems"]
  let counts := #[Severity.P0, .P1, .P2].map fun sev =>
    s!"{sev} {(r.findings.filter (·.severity == sev)).size}"
  lines := lines.push (String.intercalate " | " (counts.push s!"errors {r.errors.size}").toList)
  if r.proofs.any (·.metrics.dag > 0) then
    let closed := (r.proofs.filter (·.axioms.isEmpty)).size
    let axs := r.proofs.foldl (fun (s : NameSet) p => p.axioms.foldl (·.insert ·) s) {}
    lines := lines.push s!"{closed} axiom-free | axiom union {axs.toArray.qsort Name.lt}"
  -- Keep scalar churn readable on large specializations. JSON retains every instruction.
  let mut counts : Std.HashMap (Name × String) Nat := {}
  for f in r.findings do
    if f.rule == "ir.box" || f.rule == "ir.unbox" then
      let k := (f.decl, f.rule)
      counts := counts.insert k (counts.getD k 0 + 1)
  for f in r.findings do
    let k := (f.decl, f.rule)
    let count := counts.getD k 1
    if count == 0 then continue
    if count > 1 then
      lines := lines.push s!"{f} (+{count-1} other sites)"
      counts := counts.insert k 0
    else lines := lines.push (toString f)
  if !r.costs.isEmpty then
    lines := lines.push s!"Nested loops | {r.costs.size} path{if r.costs.size == 1 then "" else "s"} | conditional on linear trip counts"
    for e in r.costs[:40] do lines := lines.push e.text
    if r.costs.size > 40 then
      lines := lines.push s!"{r.costs.size-40} more paths in JSON. Narrow roots with --ns."
  if let some c := r.compiled then lines := lines.push c.text
  if let some m := r.mutate then lines := lines.push m.text
  if !r.kernel.isEmpty then
    let total := r.kernel.foldl (fun t s => t + s.rawHeartbeats) 0
    lines := lines.push s!"Kernel replay | {r.kernel.size} checked | {total} raw heartbeats | top 10 including nested proofs"
    for sample in r.kernelGroups[:10] do
      lines := lines.push s!"{sample.rawHeartbeats} raw | {sample.nanos / 1000} μs | {sample.members.size} term{if sample.members.size == 1 then "" else "s"} | {sample.decl}"
    lines := lines.push "Kernel replay by module and proof head | top 10"
    for c in r.kernelClusters[:10] do
      lines := lines.push s!"{c.rawHeartbeats} raw | {c.moduleName} · {c.shape} | {c.terms} terms | peak {c.peak} in {c.hottest}"
  if !r.hotspots.isEmpty then
    lines := lines.push s!"Hotspot unfolding bisect | top {r.hotspots.size}"
    for h in r.hotspots do
      let topCulprits := (h.culprits[:5].toArray.map fun c => s!"{c.decl}(Δ={c.deltaHeartbeats}, strict={c.strictlyRequired}, {c.comparison})").toList
      lines := lines.push s!"{h.rawHeartbeats} raw | {h.decl} | probes: {String.intercalate ", " topCulprits}"
  for err in r.errors do lines := lines.push s!"ERROR {err}"
  return String.intercalate "\n" lines.toList

private def namesFor (env : Environment) (scope : Scope) : Array Name := Id.run do
  if let some n := scope.only then return #[n]
  if scope.modules.isEmpty then
    return env.constants.fold (fun a n _ => if scope.accepts n then a.push n else a) #[]
  let mut ns := #[]
  for m in scope.modules do
    if let some i := env.getModuleIdx? m then
      ns := ns ++ (env.header.moduleData[i.toNat]!.constNames.filter scope.accepts)
  return ns

private def bodiesFor (env : Environment) (scope : Scope) : Array IR.Decl := Id.run do
  if let some n := scope.only then
    return #[n, n ++ `_redArg].filterMap (IRFbip.find? env ·)
  let mut ds := if scope.modules.isEmpty then (IR.getDecls env).toArray else #[]
  let ms := if scope.modules.isEmpty then env.header.moduleNames else scope.modules
  for m in ms do
    if let some i := env.getModuleIdx? m then
      for d in IRFbip.moduleDecls env i do
        if scope.accepts d.name then ds := ds.push d
  return ds.filter fun d => scope.accepts d.name

inductive Mode where
  | all | fbip | algo | proofs | compiled | statements
  deriving BEq

structure AuditOptions where
  kernel : Bool := false
  compiled : Bool := false
  follow : Option Name := none
  mutate : Bool := false
  bisectHotspots : Bool := false
  runtimeFree : Bool := false
  runtimeFreeNs : Option Name := none
  jobs : Nat := 1
  deriving Inhabited

/-- Scope restricts roots. A kernel barrier can be reported on a helper
outside the selection, with the selected theorem as its witness. -/
def audit (scope : Scope) (mode := Mode.all) (limits : ProofHealth.Limits := {})
    (opts : AuditOptions := {}) :
    MetaM Report := withoutModifyingEnv do
  let env ← getEnv
  let mut r : Report := { scope, limits }
  let wantKernel := opts.kernel || opts.bisectHotspots
  for m in scope.modules do
    if (env.getModuleIdx? m).isNone then throwError "module not imported: {m}"
  let typed := mode == .proofs || mode == .statements
  let bodies := if typed then #[] else (bodiesFor env scope).map fun entry =>
    match IR.findEnvDecl env entry.name with
    | some (decl@(.fdecl ..)) => decl
    | _ => entry
  let analysis := Cost.inspect bodies (IRFbip.find? env)
  if !typed then
    r := {r with costs := analysis.costs}
    if mode == .algo then
      r := {r with irBodies := analysis.roots.size}
  let wantCompiled := mode == .compiled || opts.compiled
  if mode == .all || mode == .fbip || wantCompiled then
    let fs := CSimpAudit.deadFields env analysis.roots (IRFbip.find? env)
    r := {r with findings := r.findings ++ fs}
  if mode == .all || wantCompiled then
    let fs := Compiled.findings env scope.modules scope.accepts analysis.roots
    r := {r with findings := r.findings ++ fs}
  if wantCompiled then
    let c := Compiled.inspect env scope.modules scope.accepts opts.follow
    r := {r with compiled := some c}
    if mode == .compiled then return {r with irBodies := c.selected, findings := rank r.findings}
  let names := if mode == .fbip then #[] else (namesFor env scope).qsort Name.lt
  let mut index : AlgoPathology.Index := {}
  let mut seen : NameSet := {}
  let mut todo := names
  let mut i := 0
  while i < todo.size do
    let n := todo[i]!
    i := i+1
    if seen.contains n then continue
    seen := seen.insert n
    try
      match env.find? n with
      | some (.thmInfo th) =>
        if mode == .statements then
          r := { r with proofs := r.proofs.push { decl := n, metrics := default, axioms := #[] } }
        if scope.accepts n && (mode == .all || mode == .proofs) then
          let (data, fs) ← withCurrHeartbeats <| ProofHealth.audit th limits
          r := { r with proofs := r.proofs.push data, findings := r.findings ++ fs }
          if wantKernel then
            let sample ← KernelProfile.measure env th
            r := { r with kernel := r.kernel.push sample }
      | some (.defnInfo d) =>
        if (mode == .all || mode == .algo) && (← AlgoPathology.executable env d) then
          let s ← withCurrHeartbeats <| AlgoPathology.summarize d
          index := index.insert n s
          for site in s.sites do
            if !seen.contains site.op && env.getModuleIdxFor? n == env.getModuleIdxFor? site.op then
              todo := todo.push site.op
      | _ => pure ()
    catch ex =>
      r := { r with errors := r.errors.push s!"{n}: {← ex.toMessageData.toString}" }
  if mode == .all || mode == .proofs then
    try
      let scopeFs ← withCurrHeartbeats <| ProofHealth.auditScope env names (single := scope.only.isSome)
      r := { r with findings := r.findings ++ scopeFs }
    catch ex =>
      r := { r with errors := r.errors.push s!"ProofHealth.auditScope: {← ex.toMessageData.toString}" }
  if mode == .all || typed then
    try
      let fs ← Statements.auditScope env names opts.jobs
      -- `ProofHealth` already reports a bare premise that is the conclusion.
      r := { r with findings := r.findings ++ fs.filter fun f =>
        f.rule != "spec.restated_premise" || !r.findings.any fun g => g.rule == "spec.identity" && g.decl == f.decl }
      if mode == .statements then
        r := { r with findings := r.findings ++ (← SpecCoverage.auditScope env names) }
    catch ex =>
      r := { r with errors := r.errors.push s!"Statements: {← ex.toMessageData.toString}" }
  for n in names do
    if index.contains n then
      r := { r with definitions := r.definitions+1, findings := r.findings ++ AlgoPathology.findings index n }
  if opts.mutate && (mode == .all || mode == .proofs || mode == .algo) then
    try
      let (mReport, mFs) ← Mutate.run env names
      r := { r with mutate := some mReport, findings := r.findings ++ mFs }
    catch ex =>
      r := { r with errors := r.errors.push s!"Mutate: {← ex.toMessageData.toString}" }
  if mode == .all || mode == .fbip then
    let mut visited : NameSet := {}
    let irMap := bodies.foldl (fun (m : Std.HashMap Name IR.Decl) d => m.insert d.name d) {}
    let resolve := fun n => irMap[n]? <|> IRFbip.find? env n <|> IR.findEnvDecl env n
    for d in bodies do
      if visited.contains d.name then continue
      visited := visited.insert d.name
      if let .fdecl .. := d then
        try
          let fs ← withCurrHeartbeats <| IRFbip.audit d analysis.roots[d.name]?
          r := { r with irBodies := r.irBodies+1, findings := r.findings ++ fs }
          if (opts.runtimeFree || IRFbip.runtimeFreeAttr.hasTag env d.name) &&
              opts.runtimeFreeNs.all (fun pre => pre.isPrefixOf d.name || pre.isPrefixOf (privateToUserName d.name)) then
            r := { r with findings := r.findings ++ IRFbip.inspectRuntimeFree d resolve }
        catch ex =>
          r := { r with errors := r.errors.push s!"IR {d.name}: {← ex.toMessageData.toString}" }
  let fs := r.findings.map fun f => Id.run do
    if f.rule != "algo.duplicate" then return f
    if let some (.fdecl _ _ _ body _) := IRFbip.find? env f.decl then
      let count := IRFbip.selfCalls f.decl body
      if count == 1 then
        return { f with severity := .P2, detail := "duplicate in typed equation, only one direct self-call site survives in IR" }
      if count > 1 then return { f with detail := s!"{f.detail} ({count} IR self-call sites)" }
    return f
  let mut kernel := r.kernel.qsort fun a b =>
    if a.rawHeartbeats == b.rawHeartbeats then Name.lt a.decl b.decl else a.rawHeartbeats > b.rawHeartbeats
  let mut hotspots : Array KernelProfile.HotspotBisect := #[]
  if opts.bisectHotspots && !kernel.isEmpty then
    try
      let (annotated, hs) ← KernelProfile.bisectHotspots env kernel
      kernel := annotated
      hotspots := hs
    catch ex =>
      r := { r with errors := r.errors.push s!"HotspotBisect: {← ex.toMessageData.toString}" }
  return { r with
    findings := rank fs, errors := r.errors.qsort (· < ·), kernel, hotspots
    kernelGroups := KernelProfile.groups kernel
    kernelClusters := KernelProfile.clusters kernel }

def namespaceName (s : String) : Name := (s.dropSuffix ".").toString.toName

private def runCommand (scope : Scope) (mode : Mode) : CommandElabM Unit := do
  let r ← liftTermElabM <| audit scope mode
  if r.definitions + r.proofs.size + r.irBodies == 0 && r.findings.isEmpty && r.errors.isEmpty then
    throwError "no matching declaration with an available body for this audit"
  logInfo r.text
  for p in r.proofs do
    logInfo m!"{p.decl} DAG {p.metrics.dag}, tree {if p.metrics.capped then ">" else ""}{p.metrics.tree}, axioms {p.axioms}"
  if !r.errors.isEmpty then throwError "audit incomplete"

private def runOne (id : Syntax) (mode : Mode) : CommandElabM Unit := do
  let n ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  runCommand { only := some n } mode

elab "#audit_fbip " id:ident : command => runOne id .fbip
elab "#audit_algo " id:ident : command => runOne id .algo
elab "#audit_proofs " id:ident : command => runOne id .proofs
elab "#audit_ns " s:str : command => runCommand { ns := namespaceName s.getString } .all

end LeanAudit
