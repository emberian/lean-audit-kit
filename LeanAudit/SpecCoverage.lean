import LeanAudit.AlgoPathology
import LeanAudit.Probe

/-!
Check assumptions and the observable behavior constrained by public theorem
statements. Scope selects the declarations to report. Producers and statements
in other namespaces and importing modules still supply evidence.
-/

open Lean Meta

namespace LeanAudit.SpecCoverage

private def publicUser (env : Environment) (n : Name) : Bool :=
  Probe.project env n && !isPrivateName n && !Twins.hidden env n

/-- A use of a project constant can only occur locally or in a module whose
import closure includes its defining module. -/
private def consumers (env : Environment) (roots : NameSet) : Array Name := Id.run do
  let mut names := env.constants.map₂.toList.toArray.map Prod.fst
  let mut seeds := {}
  for n in roots do
    if let some i := env.getModuleIdxFor? n then seeds := seeds.insert i.toNat
  if !seeds.isEmpty then
    for i in Probe.dependentModules env seeds do
      names := names ++ env.header.moduleData[i]!.constNames
  return names

private def unfoldAbbrev? (env : Environment) (e : Expr) : Option Expr := do
  let .const n ls := e.getAppFn | none
  guard (Probe.project env n)
  let some (.defnInfo d) := env.find? n | none
  guard (d.hints.isAbbrev && !env.isProjectionFn n)
  return (d.value.instantiateLevelParams d.levelParams ls).beta e.getAppArgs

private def binderType (env : Environment) (t : Expr) : Expr := Id.run do
  let mut t := t.consumeMData
  for _ in [:2] do
    let some body := unfoldAbbrev? env t | break
    t := body.consumeMData
  return t

/-! ## Assumptions -/

/-- Root-only lookup ignores the arguments, including generic parameters.
Synthesis of a closed type must not see the very binder under inspection. -/
private def classIssue? (t : Expr) (c : Name) : MetaM (Option String) := do
  let (entries, _) ← (← getGlobalInstancesIndex).getMatchLiberal t
  let erased ← getErasedInstances
  unless entries.any (fun e => e.globalName?.any (!erased.contains ·)) do
    return some s!"no registered instances of {c}"
  if !t.hasFVar then
    let found ← Probe.isolated <| withLCtx {} {} do
      return (← synthInstance? t).isSome
    unless found do return some s!"cannot synthesize {(← ppExpr t).pretty} without local assumptions"
  return none

private def proofRecord (env : Environment) (n : Name) : MetaM Bool := do
  let some info := getStructureInfo? env n | return false
  if isClass env n then return false
  for field in info.fieldInfo do
    let some proj := env.find? field.projFn | continue
    -- Quantifying the parameters and receiver preserves a propositional result.
    if ← isProp proj.type then return true
  return false

private structure Assumptions where
  issues : Findings := #[]
  records : Array (Name × Name) := #[]
  checked : Std.HashMap Name Bool := {}
  targets : NameSet := {}

private def inspectBinders (env : Environment) (d : TheoremVal) (acc : Assumptions) :
    MetaM Assumptions :=
  forallTelescope d.type fun xs _ => do
    let mut acc := acc
    for x in xs do
      let ld ← x.fvarId!.getDecl
      let t := binderType env ld.type
      let some n := t.getAppFn.constName? | continue
      unless Probe.project env n do continue
      if ld.binderInfo.isInstImplicit && isClass env n then
        if let some why ← classIssue? t n then
          acc := {acc with issues := acc.issues.push ⟨.P0, "spec.uninhabited_class", d.name, why⟩}
      else
        let relevant ← match acc.checked[n]? with
          | some b => pure b
          | none => proofRecord env n
        acc := {acc with checked := acc.checked.insert n relevant}
        if relevant then
          acc := {acc with records := acc.records.push (d.name, n), targets := acc.targets.insert n}
    return acc

private def takes (env : Environment) (type : Expr) (s : Name) : Bool := Id.run do
  let mut t := type
  while let .forallE _ dom body _ := t.consumeMData do
    if (binderType env dom).isAppOf s then return true
    t := body
  return false

/-- Search once for all records. Ignore generated constructors, eliminators
and injection lemmas, but accept private definitions and genuine instances. -/
private def unproduced (env : Environment) (targets : NameSet) : NameSet := Id.run do
  if targets.isEmpty then return {}
  let mut ctors : Std.HashMap Name Name := {}
  for s in targets do
    if let some (.inductInfo i) := env.find? s then
      for c in i.ctors do ctors := ctors.insert c s
  let mut missing := targets
  for n in consumers env targets do
    let some ci := env.find? n | continue
    let some value := ci.value? (allowOpaque := true) | continue
    if Twins.hidden env (privateToUserName n) && !isInstanceCore env n then continue
    if let some s := (binderType env ci.type.getForallBody).getAppFn.constName? then
      if missing.contains s && !takes env ci.type s then missing := missing.erase s
    if missing.isEmpty then break
    for c in value.getUsedConstants do
      let some s := ctors[c]? | continue
      if missing.contains s && !takes env ci.type s then missing := missing.erase s
    if missing.isEmpty then break
  return missing

/-! ## Observations in statements -/

private def shapeField (env : Environment) (proj : Name) : Bool := Id.run do
  let .str _ field := proj | return false
  unless ["size", "len", "numslots"].any (fun pattern : String => field.toLower.contains pattern) do return false
  let some ci := env.find? proj | return false
  let result := ci.type.getForallBody
  return result.isConstOf `Nat || result.isConstOf `UInt32

private def observer (n : Name) : Bool :=
  [`ByteArray.size, `Array.size, `List.length, `String.length, `Option.isSome,
   `Option.isNone, `Except.isOk, `ByteArray.isEmpty, `Array.isEmpty, `List.isEmpty,
   `String.isEmpty].contains n

/-- Only the receiver is observed. Follow projections on the way to a size
query, as in `(emit x).bytes.size`. Negation around an emptiness query leaves
that query intact, whereas negating an arbitrary Bool observes its value. -/
private def shapeReceiver (env : Environment) (n : Name) (arity : Nat) (shape : Bool) : Bool :=
  observer n || (env.getProjectionFnInfo? n).any fun info =>
    arity == info.numParams + 1 && (shape || shapeField env n)

/-- Visit maximal applications. Shared expressions can be used both under an
observer and directly in a relation, so context is part of the visited key.
The per-theorem map counts a repeated occurrence just once. -/
private def observations (env : Environment) (roots : NameSet) (type : Expr) :
    Std.HashMap Name Bool := Id.run do
  let mut seen : Std.HashSet (Expr × Bool × Nat) := {}
  let mut todo := [(type, false, 2)]
  let mut uses : Std.HashMap Name Bool := {}
  while let key@(e, shape, depth) :: rest := todo do
    todo := rest
    if seen.contains key then continue
    seen := seen.insert key
    match e with
    | .app .. | .const .. =>
      let fn := e.getAppFn.consumeMData
      let args := e.getAppArgs
      let mut receiver := false
      if let .const n _ := fn then
        if roots.contains n then uses := uses.insert n (shape && uses.getD n true)
        if depth > 0 then
          if let some body := unfoldAbbrev? env e then
            todo := (body, shape, depth-1) :: todo
            continue
        receiver := shapeReceiver env n args.size shape
      else if fn.isLambda || fn.isApp then
        todo := (fn.beta args, shape, depth) :: todo
        continue
      else
        todo := (fn, false, depth) :: todo
      for arg in args, i in [:args.size] do
        todo := (arg, receiver && i+1 == args.size, depth) :: todo
    | .proj s i v =>
      let proj := (getStructureInfo? env s).bind (·.getProjFn? i)
      todo := (v, shape || proj.any (shapeField env), depth) :: todo
    | .forallE _ t b _ | .lam _ t b _ => todo := (t, false, depth) :: (b, false, depth) :: todo
    | .letE _ t v b _ =>
      todo := (t, false, depth) :: (b.instantiate1 v, shape, depth) :: todo
    | .mdata _ b => todo := (b, shape, depth) :: todo
    | _ => pure ()
  return uses

private structure Coverage where
  onlyShape : Bool := true
  statements : Array Name := #[]
  deriving Inhabited

private def coverage (env : Environment) (roots : NameSet) : Std.HashMap Name Coverage := Id.run do
  let mut index : Std.HashMap Name Coverage := {}
  if roots.isEmpty then return index
  for n in consumers env roots do
    let some (.thmInfo th) := env.find? n | continue
    unless publicUser env n do continue
    for (f, shape) in observations env roots th.type do
      let prev := index.getD f {}
      index := index.insert f ⟨prev.onlyShape && shape, prev.statements.push n⟩
  return index

/-- Follow two edges into statements, predicates and abbreviations. Proofs
and executable bodies would supply spurious constructor coverage. -/
private def statementCone (env : Environment) (statements : Array Name) : NameSet := Id.run do
  let mut seen := {}
  let mut todo := statements
  for depth in [:3] do
    let mut next := #[]
    for name in todo do
      let some ci := env.find? name | continue
      let e ← match ci with
        | .thmInfo d => pure d.type
        | .defnInfo d =>
          if d.hints.isAbbrev || d.type.getForallBody.isProp then pure d.value else continue
        | _ => continue
      for n in e.getUsedConstants do
        if seen.contains n || !Probe.project env n then continue
        seen := seen.insert n
        if depth < 2 then next := next.push n
    todo := next
  return seen

private def branches (env : Environment) (d : DefinitionVal) (statements : Array Name) :
    MetaM Findings :=
  lambdaTelescope d.value fun _ body => do
    let some m ← matchMatcherApp? body.consumeMData | return #[]
    let mut types : NameSet := {}
    for discr in m.discrs do
      let some n := (← whnf (← inferType discr)).getAppFn.constName? | continue
      if let some (.inductInfo i) := env.find? n then
        if Probe.project env n && i.ctors.length >= 3 then types := types.insert n
    if types.isEmpty then return #[]
    let cone := statementCone env statements
    let mut fs := #[]
    for n in types do
      let some (.inductInfo i) := env.find? n | continue
      let missing := i.ctors.filter (!cone.contains ·)
      let covered := i.ctors.length - missing.length
      if covered > 0 && !missing.isEmpty then
        let detail := s!"{covered}/{i.ctors.length} constructors of {n} covered in theorem statements; missing: {missing}"
        fs := fs.push ⟨.P2, "spec.missing_ctor_branch", d.name, detail⟩
    return fs

def auditScope (env : Environment) (decls : Array Name) : MetaM Findings := do
  let mut assumptions : Assumptions := {}
  let mut roots : NameSet := {}
  for n in decls do
    unless publicUser env n do continue
    match env.find? n with
    | some (.thmInfo d) =>
      assumptions ← withCurrHeartbeats <| inspectBinders env d assumptions
    | some (.defnInfo d) =>
      -- A constant is its own specification; the length of a tag is all there is to prove.
      unless isInstanceCore env n || !d.type.isForall do roots := roots.insert n
    | _ => pure ()
  let mut fs := assumptions.issues
  let missing := unproduced env assumptions.targets
  for (decl, s) in assumptions.records do
    if missing.contains s then
      fs := fs.push ⟨.P1, "spec.record_hypothesis", decl,
        s!"{s} carries proofs but no producer constructs it without assuming it"⟩
  for (n, use) in coverage env roots do
    let some (.defnInfo d) := env.find? n | continue
    unless ← withCurrHeartbeats <| AlgoPathology.executable env d do continue
    if use.onlyShape then
      let count := use.statements.size
      fs := fs.push ⟨.P1, "spec.shape_only_coverage", n,
        s!"{count} theorem{if count == 1 then "" else "s"} covering only size, tag or emptiness"⟩
    else
      fs := fs ++ (← withCurrHeartbeats <| branches env d use.statements)
  return fs

end LeanAudit.SpecCoverage
