import LeanAudit.Probe

open Lean

namespace LeanAudit.KernelProfile

structure Sample where
  decl : Name
  moduleName : Name
  rawHeartbeats : Nat
  nanos : Nat
  nestedRefs : Array Name := #[]
  shape : String := "other"
  unfoldedDefs : Array Name := #[]
  deriving Inhabited, ToJson

/-- Classify the elaborated proof, outside the timed region. A reflexivity
subterm in a rewrite proof does not make the whole proof reflexive. -/
private partial def shape (e : Expr) : String :=
  match e with
  | .lam _ _ b _ | .mdata _ b | .letE _ _ _ b _ => shape b
  | _ =>
    let head := e.getAppFn.constName?.getD .anonymous
    if head == `of_decide_eq_true || head == `of_decide_eq_false then "decide"
    else if head == `Eq.refl || head == `rfl then "refl"
    else if head == `Eq.rec || head == `Eq.mp || head == `Eq.mpr || head == `Eq.ndrec then "transport"
    else if head.isAnonymous then "other" else toString head

/-- Keep the pure kernel call between the IO reads, even in optimized builds. -/
@[noinline] private def check (env : Kernel.Environment) (decl : Declaration)
    (cancel : Option IO.CancelToken) : IO (Except Kernel.Exception Kernel.Environment) :=
  pure (env.addDeclCore 0 0 decl cancel)

/-- Recheck just the signature and proof against the existing kernel environment.
The generated environment is discarded. This is a profiler, not a trust check. -/
def measure (env : Environment) (d : TheoremVal) : IO Sample := do
  let k := env.toKernelEnv
  let name := d.name ++ `_leanAuditReplay
  if k.find? name |>.isSome then throw <| .userError s!"replay name collision: {name}"
  let decl := Declaration.thmDecl { d with name, all := [name] }
  let start ← IO.monoNanosNow
  let (result, rawHeartbeats) ← withHeartbeats (check k decl none)
  let nanos := (← IO.monoNanosNow) - start
  if let .error e := result then throw <| .userError (← e.toMessageData {} |>.toString)
  let moduleName := ((env.getModuleIdxFor? d.name).map fun i =>
    env.header.moduleNames[i.toNat]!).getD env.mainModule
  let nestedRefs := d.value.getUsedConstants.filter fun n => n != d.name && d.name.isPrefixOf n
  return { decl := d.name, moduleName, rawHeartbeats, nanos, nestedRefs := nestedRefs.qsort Name.lt, shape := shape d.value }

structure Group where
  decl : Name
  members : Array Name
  rawHeartbeats : Nat
  nanos : Nat
  deriving Inhabited, ToJson

/-- Partition samples by nested proof references. A name prefix by itself
is insufficient. If two ancestors refer to a child, use the closest one.
Prefix length strictly decreases on parent edges. -/
def groups (samples : Array Sample) : Array Group := Id.run do
  let mut parents : Std.HashMap Name Name := {}
  for s in samples do
    for n in s.nestedRefs do
      if n != s.decl && s.decl.isPrefixOf n &&
          (parents.getD n .anonymous).isPrefixOf s.decl then
        parents := parents.insert n s.decl
  let mut sums : Std.HashMap Name Group := {}
  for s in samples do
    let mut n := s.decl
    while let some p := parents[n]? do n := p
    let g := sums.getD n ⟨n, #[], 0, 0⟩
    sums := sums.insert n ⟨n, g.members.push s.decl, g.rawHeartbeats+s.rawHeartbeats, g.nanos+s.nanos⟩
  return sums.values.toArray.qsort fun a b =>
    if a.rawHeartbeats == b.rawHeartbeats then Name.lt a.decl b.decl else a.rawHeartbeats > b.rawHeartbeats

structure Cluster where
  moduleName : Name
  shape : String
  terms : Nat
  rawHeartbeats : Nat
  hottest : Name
  peak : Nat
  deriving Inhabited, ToJson

/-- A second, disjoint partition of the individual measurements. Never
charge a child once in its own bucket and again to its parent. -/
def clusters (samples : Array Sample) : Array Cluster := Id.run do
  let mut table : Std.HashMap (Name × String) Cluster := {}
  for s in samples do
    let key := (s.moduleName,s.shape)
    let c := table.getD key ⟨s.moduleName,s.shape,0,0,s.decl,0⟩
    let peak := max c.peak s.rawHeartbeats
    let hottest := if c.peak < peak || (peak == s.rawHeartbeats && Name.lt s.decl c.hottest)
      then s.decl else c.hottest
    table := table.insert key {c with peak, hottest, terms := c.terms+1, rawHeartbeats := c.rawHeartbeats + s.rawHeartbeats}
  return table.values.toArray.qsort fun a b =>
    if a.rawHeartbeats == b.rawHeartbeats then Name.lt a.hottest b.hottest else a.rawHeartbeats > b.rawHeartbeats

structure UnfoldedCulprit where
  decl : Name
  bodySize : Nat
  callDepth : Nat
  score : Nat
  hbOpaque : Nat
  hbComparison : Nat
  strictlyRequired : Bool
  deltaHeartbeats : Nat
  comparison : String
  deriving Inhabited, ToJson

structure HotspotBisect where
  decl : Name
  rawHeartbeats : Nat
  unfoldedDefs : Array Name := #[]
  skipped : Array Name := #[]
  culprits : Array UnfoldedCulprit := #[]
  deriving Inhabited, ToJson

private def exprDagSize (root : Expr) : Nat := Id.run do
  let mut visited : ExprSet := {}
  let mut stack := [root]
  let mut count := 0
  while let cur :: rest := stack do
    stack := rest
    if visited.contains cur then continue
    visited := visited.insert cur
    count := count + 1
    match cur with
    | .app f x => stack := f :: x :: stack
    | .lam _ t b _ | .forallE _ t b _ => stack := t :: b :: stack
    | .letE _ t v b _ => stack := t :: v :: b :: stack
    | .mdata _ b | .proj _ _ b => stack := b :: stack
    | _ => pure ()
  return count

private def defCallDepth (env : Environment) (root : Name) (maxDepth : Nat := 32) : Nat := Id.run do
  let rec go (n : Name) (fuel : Nat) (visiting : NameSet) : StateM (Std.HashMap Name Nat) Nat := do
    match fuel with
    | 0 => return 0
    | fuel' + 1 =>
      if visiting.contains n then return 0
      if let some d := (← get)[n]? then return d
      let some (.defnInfo dv) := env.find? n | return 0
      let mut best := 0
      let nextVisiting := visiting.insert n
      for c in dv.value.getUsedConstants do
        if c != n && !isAuxRecursor env c && !isNoConfusion env c && !env.isProjectionFn c then
          if let some (.defnInfo _) := env.find? c then
            let sub ← go c fuel' nextVisiting
            if sub + 1 > best then best := sub + 1
      modify (·.insert n best)
      return best
  let (d, _) := (go root maxDepth {}).run {}
  return d

@[noinline] private def checkBounded (env : Kernel.Environment) (maxHeartbeats : USize)
    (decl : Declaration) : IO (Except Kernel.Exception Kernel.Environment) :=
  pure (env.addDeclCore maxHeartbeats 0 decl none)

/-- Follow definitions and lemma *signatures*. The kernel does not look
through a theorem proof at a use site. Return dependencies before users. -/
private def dependencyOrder (env : Environment) (d : TheoremVal) : Array ConstantInfo := Id.run do
  let mut stack := (d.value.getUsedConstants ++ d.type.getUsedConstants).toList.map (·, false)
  let mut seen : NameSet := {}
  let mut result := #[]
  while let (n, done) :: rest := stack do
    stack := rest
    if !Probe.project env n then continue
    let some ci := env.find? n | continue
    if done then result := result.push ci; continue
    if seen.contains n then continue
    seen := seen.insert n
    let deps := match ci with
      | .defnInfo v => v.type.getUsedConstants ++ v.value.getUsedConstants
      | .thmInfo v => v.type.getUsedConstants
      | _ => #[]
    if deps.isEmpty then continue
    stack := (n,true) :: stack
    for c in deps do stack := (c,false) :: stack
  return result

private structure Cut where
  type : Expr
  value : Expr
  label : String

/-- Abstract one proof argument of the outer application at its expected
type. The final fallback abstracts the root proof (a whole-proof bound). -/
private def proofCuts (d : TheoremVal) (ax : Name) : MetaM (Array Cut) := do
  let h := mkConst ax (d.levelParams.map Level.param)
  let cuts ← tryCatchRuntimeEx (Probe.bounded 250000 do
    Meta.lambdaTelescope d.value fun xs e => do
      let f := e.getAppFn
      let args := e.getAppArgs
      let mut t ← Meta.inferType f
      let mut cuts := #[]
      for i in [:args.size] do
        let .forallE _ dom body _ ← Meta.whnf t | break
        if args[i]!.isApp && (← Meta.isProp dom) then
          let v ← Meta.mkLambdaFVars xs (mkAppN f (args.set! i (mkAppN h xs)))
          cuts := cuts.push (Cut.mk (← Meta.mkForallFVars xs dom) v s!"proof argument {i}")
        t := body.instantiate1 args[i]!
      return cuts) (fun _ => pure #[])
  return cuts.push ⟨d.type,h,"whole proof upper bound"⟩

private def experiment (env : Environment) (d : TheoremVal) (order : Array ConstantInfo)
    (c : DefinitionVal) (cuts : Array Cut) (ax : Name) (cap : USize) (baseline : Nat) :
    IO (Option UnfoldedCulprit) := do
  let mut k := env.toKernelEnv
  let op := c.name ++ `_auditOpaque
  let .ok k0 ← checkBounded k cap (.opaqueDecl {
      name := op, levelParams := c.levelParams,
      type := c.type, value := c.value, isUnsafe := false, all := [op] }) | return none
  k := k0
  let mut names := ({} : Std.HashMap Name Name).insert c.name op
  for ci in order do
    if ci.name == c.name then continue
    let type := Probe.rename names ci.type
    let n := ci.name ++ `_auditLift
    let decl ← match ci with
      | .defnInfo v => do
        let value := Probe.rename names v.value
        if type == v.type && value == v.value then continue
        pure (.defnDecl { v with name := n, type, value, all := [n] })
      | .thmInfo th => do
        if type == th.type then continue
        pure (.axiomDecl {name := n, levelParams := th.levelParams, type, isUnsafe := false})
      | _ => continue
    -- A failed setup is not evidence that the target proof unfolded c.
    let .ok next ← checkBounded k cap decl | return none
    k := next
    names := names.insert ci.name n
  let replay (k : Kernel.Environment) (v : Expr) := do
    let name := d.name ++ `_auditBisect
    let decl := Declaration.thmDecl { d with
      name, all := [name],
      type := Probe.rename names d.type, value := Probe.rename names v }
    withHeartbeats (checkBounded k cap decl)
  let (res,hbOpaque) ← replay k d.value
  let mut strict := false
  let mut hb := hbOpaque
  let mut method := "opaque replay"
  if let .error err := res then
    match err with
    | .declTypeMismatch .. | .appTypeMismatch .. | .exprTypeMismatch .. | .letTypeMismatch .. =>
      strict := true
    | _ => return none
    let mut found := false
    for cut in cuts do
      let decl := Declaration.axiomDecl {
        name := ax, levelParams := d.levelParams,
        type := Probe.rename names cut.type, isUnsafe := false}
      let .ok k' ← checkBounded k cap decl | continue
      let (.ok _, measured) ← replay k' cut.value | continue
      hb := measured
      method := cut.label
      found := true
      break
    if !found then return none
  let delta := baseline - hb
  return some {
    decl := c.name, bodySize := exprDagSize c.value, callDepth := defCallDepth env c.name,
    score := delta, hbOpaque, hbComparison := hb, deltaHeartbeats := delta, strictlyRequired := strict,
    comparison := method }

/-- The failing replay's elapsed work is diagnostic only. Only successful
replays are subtracted from the original proof cost. -/
def bisectTheorem (env : Environment) (d : TheoremVal) (rawHeartbeats : Nat := 0)
    (maxHeartbeats : USize := 2000000) (maxCandidates := 64) : MetaM HotspotBisect := do
  let baseline ← if rawHeartbeats == 0 then do pure (← measure env d).rawHeartbeats else pure rawHeartbeats
  let order := dependencyOrder env d
  let ax := d.name ++ `_auditCut
  let cuts ← proofCuts d ax
  let mut culprits := #[]
  let mut skipped := #[]
  let mut count := 0
  for ci in order.reverse do
    let .defnInfo v := ci | continue
    if v.safety != .safe then continue
    if count >= maxCandidates then break
    count := count + 1
    let task ← IO.asTask (experiment env d order v cuts ax maxHeartbeats baseline) .dedicated
    if let some item ← IO.ofExcept task.get then
      culprits := culprits.push item
    else skipped := skipped.push v.name
  let ranked := culprits.qsort fun a b =>
    if a.strictlyRequired != b.strictlyRequired then a.strictlyRequired
    else if a.deltaHeartbeats != b.deltaHeartbeats then a.deltaHeartbeats > b.deltaHeartbeats
    else Name.lt a.decl b.decl
  return {decl := d.name, rawHeartbeats := baseline, culprits := ranked, skipped,
          unfoldedDefs := (ranked.filter (·.strictlyRequired)).map (·.decl)}

/-- Bisect the top-`topK` hottest theorems with `rawHeartbeats >= minHeartbeats`.
Returns the samples annotated with `unfoldedDefs` alongside detailed `HotspotBisect` records. -/
def bisectHotspots (env : Environment) (samples : Array Sample)
    (topK : Nat := 5) (minHeartbeats : Nat := 50000) :
    MetaM (Array Sample × Array HotspotBisect) := do
  let sorted := samples.qsort fun a b =>
    if a.rawHeartbeats == b.rawHeartbeats then Name.lt a.decl b.decl
    else a.rawHeartbeats > b.rawHeartbeats
  let mut hotspots : Array HotspotBisect := #[]
  let mut byDecl : Std.HashMap Name (Array Name) := {}
  let mut count := 0
  for s in sorted do
    if count >= topK || s.rawHeartbeats < minHeartbeats then break
    let some (.thmInfo d) := env.find? s.decl | continue
    let b ← bisectTheorem env d s.rawHeartbeats (maxHeartbeats := max 2000000 (USize.ofNat (s.rawHeartbeats * 4)))
    hotspots := hotspots.push b
    byDecl := byDecl.insert s.decl b.unfoldedDefs
    count := count + 1
  let updated := samples.map fun s =>
    match byDecl[s.decl]? with
    | some defs => { s with unfoldedDefs := defs }
    | none => s
  return (updated, hotspots)

end LeanAudit.KernelProfile
