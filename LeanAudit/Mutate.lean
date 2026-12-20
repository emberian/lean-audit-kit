import LeanAudit.Probe
import LeanAudit.AlgoPathology

open Lean Meta

namespace LeanAudit.Mutate

inductive MutantKind where
  | dropAndLeft
  | dropAndRight
  | dropOrLeft
  | dropOrRight
  | negateBool
  | stagnateSub
  | dropAddRight
  | flipLiteral
  | flipOrder
  | dropResult
  | swapBranches
  | takeThen
  | takeElse
  | dropLeft
  | dropRight
  | swapArithmetic
  deriving Inhabited, BEq, Repr

instance : ToString MutantKind where
  toString
    | .dropAndLeft  => "dropAndLeft"
    | .dropAndRight => "dropAndRight"
    | .dropOrLeft   => "dropOrLeft"
    | .dropOrRight  => "dropOrRight"
    | .negateBool   => "negateBool"
    | .stagnateSub  => "stagnateSub"
    | .dropAddRight => "dropAddRight"
    | .flipLiteral => "flipLiteral"
    | .flipOrder => "flipOrder"
    | .dropResult => "dropResult"
    | .swapBranches => "swapBranches"
    | .takeThen => "takeThen"
    | .takeElse => "takeElse"
    | .dropLeft => "dropLeft"
    | .dropRight => "dropRight"
    | .swapArithmetic => "swapArithmetic"

instance : ToJson MutantKind := ⟨fun k => toJson (toString k)⟩

structure Survivor where
  defName : Name
  mutantKind : MutantKind
  siteIndex : Nat
  survivingTheorems : Array Name
  deriving Inhabited, ToJson

structure MutateReport where
  totalMutants : Nat := 0
  oversizedCones : Array Name := #[]
  testedDefinitions : Array Name := #[]
  killedByKernel : Nat := 0
  killedBySemanticEval : Nat := 0
  eqMediatedUnrefuted : Nat := 0
  inconclusive : Nat := 0
  counterexamples : Array String := #[]
  semanticSurvivors : Array Survivor := #[]
  survived : Nat := 0
  killRatePct : Nat := 100
  survivors : Array Survivor := #[]
  deriving Inhabited, ToJson

structure Options where
  maxMutantsPerDef : Nat := 16
  maxTotalMutants : Nat := 200
  maxConeSize : Nat := 512
  maxHeartbeats : USize := 30000
  deriving Inhabited

private abbrev Changes := Array (MutantKind × Expr)

private partial def orderFlips (p : Expr) (fuel := 16) : MetaM (Array Expr) := do
  if fuel == 0 then return #[]
  let a := p.getAppArgs
  let f := p.getAppFn
  if a.size == 4 then
    try
      if f.isConstOf `LT.lt then return #[← mkLE a[2]! a[3]!]
      if f.isConstOf `LE.le then return #[← mkLT a[2]! a[3]!]
    catch _ => return #[]
  unless f.isConstOf `And || f.isConstOf `Or || f.isConstOf `Not do return #[]
  let mut out := #[]
  for i in [:a.size] do
    for changed in ← orderFlips a[i]! (fuel-1) do
      out := out.push (mkAppN f (a.set! i changed))
  return out

private def rootMutants (e : Expr) : MetaM Changes := do
  let some f := e.getAppFn.constName? | return #[]
  let a := e.getAppArgs
  if f == `Bool.true || f == `Bool.false then
    return #[(.flipLiteral, mkConst (if f == `Bool.true then `Bool.false else `Bool.true))]
  if f == `Bool.not && a.size == 1 then return #[(.negateBool,a[0]!)]
  if f == `Bool.and && a.size == 2 then return #[(.dropAndLeft,a[1]!),(.dropAndRight,a[0]!)]
  if f == `Bool.or && a.size == 2 then return #[(.dropOrLeft,a[1]!),(.dropOrRight,a[0]!)]
  if (f == `BEq.beq || f == `bne) && a.size == 4 then
    return #[(.negateBool,mkApp (mkConst `Bool.not) e)]
  if f == `Decidable.decide && a.size == 2 then
    let mut out : Changes := #[(.negateBool,mkApp (mkConst `Bool.not) e)]
    for p in ← orderFlips a[0]! do
      try out := out.push (.flipOrder,← mkDecide p)
      catch _ => pure ()
    return out
  if (f == `cond && a.size == 4) || ((f == `ite || f == `dite) && a.size == 5) then
    let p := a[1]!
    let mut t := a[a.size-2]!
    let mut u := a.back!
    let mut out : Changes := #[]
    if f == `cond && a[0]!.isConstOf `Bool then
      if u.isConstOf `Bool.false then out := #[(.dropAndLeft,t),(.dropAndRight,p)]
      else if t.isConstOf `Bool.true then out := #[(.dropOrLeft,u),(.dropOrRight,p)]
    if f == `dite then
      -- A genuinely proof-dependent arm cannot be moved outside its context.
      let independent := fun (arm : Expr) => arm.isLambda && !arm.bindingBody!.hasLooseBVar 0
      if independent t then out := out.push (.takeThen,t.bindingBody!.lowerLooseBVars 1 1)
      if independent u then out := out.push (.takeElse,u.bindingBody!.lowerLooseBVars 1 1)
      unless independent t && independent u do return out
      t := t.bindingBody!.lowerLooseBVars 1 1
      u := u.bindingBody!.lowerLooseBVars 1 1
    else
      out := out.push (.takeThen,t) |>.push (.takeElse,u)
    if f == `cond then return out.push (.swapBranches,mkApp4 e.getAppFn a[0]! p u t)
    let ite := mkConst `ite e.getAppFn.constLevels!
    out := out.push (.swapBranches,mkApp5 ite a[0]! p a[2]! u t)
    for q in ← orderFlips p do
      try
        let inst ← synthInstance (mkApp (mkConst `Decidable) q)
        out := out.push (.flipOrder,mkApp5 ite a[0]! q inst t u)
      catch _ => pure ()
    return out
  if f == `Option.some && a.size == 2 then
    return #[(.dropResult,mkApp (mkConst `Option.none e.getAppFn.constLevels!) a[0]!)]
  if f == `Except.ok && a.size == 3 then
    try
      return #[(.dropResult,mkApp3 (mkConst `Except.error e.getAppFn.constLevels!) a[0]! a[1]! (← mkDefault a[0]!))]
    catch _ =>
      let .const err ls := a[0]!.getAppFn | return #[]
      let some (.inductInfo info) := (← getEnv).find? err | return #[]
      for ctor in info.ctors do
        let some (.ctorInfo ci) := (← getEnv).find? ctor | continue
        if ci.numFields == 0 then
          let value := mkAppN (mkConst ctor ls) (a[0]!.getAppArgs.extract 0 ci.numParams)
          return #[(.dropResult,mkApp3 (mkConst `Except.error e.getAppFn.constLevels!) a[0]! a[1]! value)]
      return #[]
  if f == `Nat.pred && a.size == 1 then return #[(.stagnateSub,a[0]!)]
  if (a.size == 6 && [`HAdd.hAdd,`HSub.hSub,`HMul.hMul,`HAnd.hAnd,`HOr.hOr,`HXor.hXor,
      `HShiftLeft.hShiftLeft,`HShiftRight.hShiftRight].contains f) ||
      (a.size == 4 && [`Add.add,`Sub.sub].contains f) ||
      (a.size == 2 && [`Nat.add,`Nat.sub].contains f) then
    let lhs := a[a.size-2]!
    let rhs := a.back!
    let add := [`HAdd.hAdd,`Add.add,`Nat.add].contains f
    let sub := [`HSub.hSub,`Sub.sub,`Nat.sub].contains f
    let drop : MutantKind := if add then .dropAddRight else if sub then .stagnateSub else .dropRight
    let mut out : Changes := #[(drop,lhs),(.dropLeft,rhs)]
    if add || sub then
      try
        let op := if add then `HSub.hSub else `HAdd.hAdd
        out := out.push (.swapArithmetic, ← mkAppM op #[lhs,rhs])
      catch _ => pure ()
    return out
  return #[]

/-- Open binders so typeclass search uses the actual operands. Rebuild just
one occurrence, including matcher continuation arguments at the call site. -/
partial def generateMutants (e : Expr) (limit : Nat := 16) : MetaM Changes := do
  if limit == 0 then return #[]
  let mut out := (← rootMutants e).extract 0 limit
  if out.size >= limit then return out
  match e with
  | .lam n t b bi =>
    return ← withLocalDecl n bi t fun x => do
      let ms ← generateMutants (b.instantiate1 x) (limit-out.size)
      return out ++ ms.map fun (k,v) => (k,.lam n t (v.abstract #[x]) bi)
  | .letE n t v b nd =>
    for (k,v') in ← generateMutants v (limit-out.size) do out := out.push (k,.letE n t v' b nd)
    return ← withLetDecl n t v fun x => do
      let ms ← generateMutants (b.instantiate1 x) (limit-out.size)
      return out ++ ms.map fun (k,w) => (k,.letE n t v (w.abstract #[x]) nd)
  | .app .. =>
    let args := e.getAppArgs
    let f := e.getAppFn
    if !f.isConst then
      for (k,v) in ← generateMutants f (limit-out.size) do out := out.push (k,mkAppN v args)
    for i in [:args.size] do
      if out.size >= limit then break
      for (k,v) in ← generateMutants args[i]! (limit-out.size) do
        out := out.push (k, mkAppN f (args.set! i v))
  | .mdata md b =>
    for (k,v) in ← generateMutants b (limit-out.size) do out := out.push (k,.mdata md v)
  | .proj s i b =>
    for (k,v) in ← generateMutants b (limit-out.size) do out := out.push (k,.proj s i v)
  | _ => pure ()
  return out

private partial def owned (env : Environment) (root : Name) (d : DefinitionVal)
    (seen : NameSet := {}) : Array DefinitionVal := Id.run do
  let mut ds := #[]
  let mut seen := seen.insert d.name
  for n in d.value.getUsedConstants do
    if !root.isPrefixOf n || seen.contains n || !isMatcherCore env n then continue
    if let some (.defnInfo child) := env.find? n then
      for v in owned env root child seen do
        if !seen.contains v.name then
          ds := ds.push v
          seen := seen.insert v.name
  return ds.push d

private def ciDeps (ci : ConstantInfo) : Array Name :=
  match ci with
  | .defnInfo d => d.type.getUsedConstants ++ d.value.getUsedConstants
  | .thmInfo t => t.type.getUsedConstants ++ t.value.getUsedConstants
  | _ => #[]

/-- The "all" list records source grouping. A safe kernel body can be
copied independently once its actual dependencies have been installed. -/
private def cloneDecl (ci : ConstantInfo) (rename : Std.HashMap Name Name) : Option Declaration :=
  let name := rename.getD ci.name ci.name
  let type := Probe.rename rename ci.type
  match ci with
  | .defnInfo d =>
    some (.defnDecl {d with name, type, value := Probe.rename rename d.value, all := [name]})
  | .thmInfo t =>
    some (.thmDecl {t with name, type, value := Probe.rename rename t.value, all := [name]})
  | _ => none

/-- Compute the topological cone of declarations lying on dependency paths from `defName`
to `userThms`. Excludes `defName` itself. -/
private def buildActiveCone (defName : Name) (userThms : Array Name)
    (fwdDeps : Std.HashMap Name (Array Name))
    (revDeps : Std.HashMap Name (Array Name)) : Array Name := Id.run do
  -- Forward reachable from defName
  let mut fwd : NameSet := ({} : NameSet).insert defName
  let mut q := #[defName]
  let mut i := 0
  while i < q.size do
    let u := q[i]!
    i := i + 1
    for v in revDeps.getD u #[] do
      if !fwd.contains v then
        fwd := fwd.insert v
        q := q.push v
  -- Backward reachable from userThms intersected with fwd
  let mut active : NameSet := {}
  let mut bq : Array Name := #[]
  for th in userThms do
    if fwd.contains th && !active.contains th then
      active := active.insert th
      bq := bq.push th
  let mut bi := 0
  while bi < bq.size do
    let u := bq[bi]!
    bi := bi + 1
    for dep in fwdDeps.getD u #[] do
      if dep != defName && fwd.contains dep && !active.contains dep then
        active := active.insert dep
        bq := bq.push dep
  -- Topological sort of `active` (dependencies before dependents)
  let mut state : Std.HashMap Name Nat := {} -- 1 = visiting, 2 = done
  let mut order : Array Name := #[]
  let sortedRoots := userThms.qsort Name.lt
  for root in sortedRoots do
    if !active.contains root || state.getD root 0 == 2 then continue
    let mut stack : List (Name × Bool) := [(root, false)]
    while let (u, done) :: rest := stack do
      stack := rest
      if state.getD u 0 == 2 then continue
      if done then
        state := state.insert u 2
        order := order.push u
      else if state.getD u 0 == 0 then
        state := state.insert u 1
        stack := (u, true) :: stack
        for dep in fwdDeps.getD u #[] do
          if active.contains dep && state.getD dep 0 == 0 then
            stack := (dep, false) :: stack
  return order

private def sample (t : Expr) (idx : Nat) : MetaM Expr := do
  let n := t.getAppFn.constName?.getD .anonymous
  if n == `Bool then return mkConst (if idx % 2 == 0 then `Bool.false else `Bool.true)
  let numbers := #[0,1,2,8,165,170,255]
  if [`Nat,`Int,`UInt8,`UInt16,`UInt32,`UInt64,`Int64,`BitVec].contains n then
    let width ← if n == `BitVec then getNatValue? t.appArg! else pure none
    let w := if n == `UInt16 then 16 else if n == `UInt32 then 32 else if n == `Int64 then 63
      else if n == `UInt8 then 8 else if n == `BitVec then min 4096 (width.getD 8) else 64
    return ← mkNumeral t (if idx % 7 == 6 then 2^w-1 else numbers[idx%7]!)
  if [`ByteArray,`List,`Array].contains n then
    let ty := if n == `ByteArray then mkConst `UInt8 else t.appArg!
    let ns := #[[],[0],[1],[0,1]][idx%4]!
    let xs ← ns.mapM fun k => mkNumeral ty k
    if n == `List then return ← mkListLit ty xs
    let arr ← mkArrayLit ty xs
    return if n == `Array then arr else mkApp (mkConst `ByteArray.mk) arr
  if let some (.inductInfo i) := (← getEnv).find? n then
    if i.ctors.length > 0 && i.ctors.length ≤ 16 then
      try
        let c := mkConst i.ctors[idx % i.ctors.length]! t.getAppFn.constLevels!
        let (args,_,result) ← forallMetaTelescope (← inferType c)
        if ← isDefEq result t then
          for arg in args do
            unless ← arg.mvarId!.isAssigned do
              let ty ← instantiateMVars (← inferType arg)
              arg.mvarId!.assign (← mkDefault ty)
          let v ← instantiateMVars (mkAppN c args)
          if !v.hasMVar then return v
      catch _ => pure ()
  mkDefault t

/-- A sampled failure is counted only after checking a proof of ¬T. In
particular a false antecedent is never a counterexample. -/
def semanticRefute? (type : Expr) : MetaM (Option String) := Probe.isolated do
  tryCatchRuntimeEx (Probe.bounded 450000 do
    let mut seen : ExprSet := {}
    let mut cols := type.getForallArity
    for row in [:49] do
      if (cols == 0 && row > 0) || (cols == 1 && row > 6) then break
      try
        let mut t := type
        let mut args := #[]
        let mut col := 0
        while t.isForall do
          let dom := t.bindingDomain!
          let prop ← isProp dom
          let arg ← if prop then do
            unless (← whnf (← mkDecide dom)).isConstOf `Bool.true do failure
            mkDecideProof dom
          else do
            let idx := if col == 0 then row%7 else (row/7 + (col-1)*(row%7))%7
            sample dom idx
          if !prop then col := col+1
          args := args.push arg
          t := t.bindingBody!.instantiate1 arg
        cols := col
        if seen.contains t then continue
        seen := seen.insert t
        if (← whnf (← mkDecide t)).isConstOf `Bool.false then
          let p ← mkDecideProof (mkNot t)
          let refutation ← withLocalDeclD `h type fun h => mkLambdaFVars #[h] (mkApp p (mkAppN h args))
          if ← Probe.validated (mkNot type) refutation 500000 then
            return some (String.intercalate ", " (← args.toList.mapM fun a => do return (← ppExpr a).pretty))
      catch _ => pure ()
    return none) (fun _ => return none)

private def equation (n : Name) : Bool :=
  match n with
  | .str _ s => ["eq_def","eq_unfold","_sunfold","splitter","elim"].contains s ||
    s.startsWith "_eq_" || (s.startsWith "eq_" && (s.drop 3).toString.toNat?.isSome)
  | _ => false

private def regenerated? (ci : ConstantInfo) (owner : Name) : MetaM (Option Name) := do
  tryCatchRuntimeEx (Probe.bounded 300000 do
    let eqs := (← getEqnsFor? owner).getD #[]
    let mut opts := eqs.push (ci.name.updatePrefix owner)
    if let some u ← getUnfoldEqnFor? owner then opts := opts.push u
    for n in opts.reverse do
      let some (.thmInfo th) := (← getEnv).find? n | continue
      if th.type.getForallArity != ci.type.getForallArity || th.levelParams.length != ci.levelParams.length then continue
      if let some (_,lhs,_) := th.type.getForallBody.eq? then
        if lhs.isAppOf owner && (n == ci.name.updatePrefix owner || eqs.size == 1) then return some n
    return none) (fun _ => return none)

private inductive Outcome where
  | invalid | kernel | refuted (name : Name) (witness : String)
  | unknown (equations : Bool)
  | survived (semantic : Bool)

private def checkDecl (cap : USize) (decl : Declaration) : MetaM (Except Kernel.Exception Environment) := do
  let env ← getEnv
  Probe.check fun _ => env.addDeclCore cap 0 decl none

private def trial (ds : Array DefinitionVal) (site : Name) (value : Expr) (cone : Array ConstantInfo)
    (users : Array Name) (idx : Nat) (cap : USize) : MetaM Outcome := Probe.isolated do
  let tag := s!"_auditMut{idx}"
  let mut rename : Std.HashMap Name Name := {}
  for d in ds do rename := rename.insert d.name (d.name.appendAfter tag)
  for ci in cone do rename := rename.insert ci.name (ci.name.appendAfter tag)
  let defMutName := rename[ds.back!.name]!
  for d in ds do
    let some decl := cloneDecl (.defnInfo (if site == d.name then {d with value} else d)) rename | return .invalid
    let .ok env ← checkDecl cap decl | return .invalid
    setEnv env
  let mediated := cone.any fun ci => ci.isTheorem && equation ci.name
  let mut semantic := false
  let mut unresolved := false
  for ci in cone do
    if equation ci.name && ci.isTheorem then
      if let some owner := rename[ci.name.getPrefix]? then
        if let some eq ← regenerated? ci owner then rename := rename.insert ci.name eq
      continue
    let some decl := cloneDecl ci rename | return .unknown mediated
    match ← checkDecl cap decl with
    | .ok env => setEnv env
    | .error err =>
      if !users.contains ci.name then continue
      let .thmDecl th := decl | return .unknown mediated
      let t := th.type
      let env ← getEnv
      if t.getUsedConstants.any (fun c => !env.contains c) then
        unresolved := true
        continue
      -- Delta-expand explicitly. Fresh kernel definitions may have no
      -- elaborator equation extension, so simp [name] alone can do nothing.
      let expanded := t.replace fun e => do
        let .const f ls := e.getAppFn | none
        guard (f == defMutName)
        let some (.defnInfo d) := env.find? f | none
        return (d.value.instantiateLevelParams d.levelParams ls).beta e.getAppArgs
      let tac ← `(tactic| first | (intros; rfl) | (simp <;> grind) | grind)
      if let some proof ← Probe.prove? t tac 79000 expanded then
        let .ok env ← checkDecl cap (.thmDecl { th with value := proof })
          | return .unknown mediated
        setEnv env
        semantic := true
        continue
      if !mediated then
        match err with
        | .declTypeMismatch .. | .appTypeMismatch .. | .exprTypeMismatch .. | .letTypeMismatch .. =>
          return .kernel
        | _ => pure ()
      if let some w ← semanticRefute? t then return .refuted ci.name w
      unresolved := true
  return if unresolved then .unknown mediated else .survived (semantic || mediated)

/-- In-RAM kernel mutation fuzzer over executable definitions in `decls`.
Uses fresh-name cone renaming in `env.toKernelEnv` (zero disk writes, zero rebuilds). -/
def run (env : Environment) (decls : Array Name) (opts : Options := {}) :
    MetaM (MutateReport × Findings) := do
  let declSet := decls.foldl (·.insert ·) ({} : NameSet)
  -- Identify target executable defs and seed modules.
  let mut targets : Array DefinitionVal := #[]
  let mut seedMods : Std.HashSet Nat := {}
  for n in decls do
    if Twins.hidden env n || isInstanceCore env n then
      continue
    if let some (.defnInfo d) := env.find? n then
      if d.safety == .safe && (← AlgoPathology.executable env d) then
        targets := targets.push d
        if let some idx := env.getModuleIdxFor? n then
          seedMods := seedMods.insert idx.toNat
  if targets.isEmpty then
    return ({}, #[])
  -- Build forward and reverse dependency maps across reachable modules + local map₂.
  let mut fwdDeps : Std.HashMap Name (Array Name) := {}
  let mut revDeps : Std.HashMap Name (Array Name) := {}
  let mut seenCand : NameSet := {}
  let addCand := fun (n : Name) (ci : ConstantInfo)
      (fwd : Std.HashMap Name (Array Name))
      (rev : Std.HashMap Name (Array Name))
      (seen : NameSet) =>
    if seen.contains n then (fwd, rev, seen)
    else match ci with
      | .defnInfo _ | .thmInfo _ =>
        let ds := ciDeps ci
        let r := ds.foldl (fun (acc : Std.HashMap Name (Array Name)) dep =>
          if dep != n then acc.insert dep ((acc.getD dep #[]).push n) else acc) rev
        (fwd.insert n ds, r, seen.insert n)
      | _ => (fwd, rev, seen)
  for (n, ci) in env.constants.map₂.toList do
    (fwdDeps, revDeps, seenCand) := addCand n ci fwdDeps revDeps seenCand
  for mIdx in Probe.dependentModules env seedMods do
    for n in env.header.moduleData[mIdx]!.constNames do
      if let some ci := env.find? n then
        (fwdDeps, revDeps, seenCand) := addCand n ci fwdDeps revDeps seenCand
  -- Fuzz each target that has at least 1 downstream user theorem in scope.
  let mut report : MutateReport := {}
  let mut findings : Findings := #[]
  let mut globalIdx := 0
  for d in targets.qsort (fun a b => Name.lt a.name b.name) do
    if report.totalMutants >= opts.maxTotalMutants then break
    -- Find forward-reachable user theorems in scope.
    let mut fwd : NameSet := ({} : NameSet).insert d.name
    let mut q := #[d.name]
    let mut qi := 0
    while qi < q.size do
      let u := q[qi]!
      qi := qi + 1
      for v in revDeps.getD u #[] do
        if !fwd.contains v then
          fwd := fwd.insert v
          q := q.push v
    let mut userThms : Array Name := #[]
    for u in q do
      if u != d.name && declSet.contains u && !Twins.hidden env u && !equation u then
        if let some (.thmInfo _) := env.find? u then
          userThms := userThms.push u
    if userThms.isEmpty then continue
    let cone := buildActiveCone d.name userThms fwdDeps revDeps
    if cone.isEmpty then continue
    if cone.size > opts.maxConeSize then
      report := {report with oversizedCones := report.oversizedCones.push d.name}
      continue
    let coneInfos := cone.filterMap env.find?
    if coneInfos.size != cone.size then continue
    let ds := owned env d.name d
    let sortedThms := userThms.qsort Name.lt
    let mut sites := 0
    for owner in ds.reverse do
      if sites >= opts.maxMutantsPerDef || report.totalMutants >= opts.maxTotalMutants then break
      let mutants ← tryCatchRuntimeEx (Probe.bounded 1500000 (generateMutants owner.value (opts.maxMutantsPerDef * 2)))
        (fun _ => pure #[])
      for (kind, mutVal) in mutants do
        if sites >= opts.maxMutantsPerDef || report.totalMutants >= opts.maxTotalMutants then break
        globalIdx := globalIdx + 1
        let result ← withCurrHeartbeats <| trial ds owner.name mutVal coneInfos sortedThms globalIdx opts.maxHeartbeats
        if let .invalid := result then continue
        if sites == 0 then report := {report with testedDefinitions := report.testedDefinitions.push d.name}
        sites := sites + 1
        report := {report with totalMutants := report.totalMutants + 1}
        match result with
        | .invalid => pure ()
        | .kernel => report := {report with killedByKernel := report.killedByKernel + 1}
        | .refuted th args =>
          report := {report with killedBySemanticEval := report.killedBySemanticEval + 1
                                 counterexamples := report.counterexamples.push s!"{d.name} #{sites} {kind}: {th} ({args})"}
        | .unknown eq =>
          report := {report with inconclusive := report.inconclusive + 1
                                 eqMediatedUnrefuted := report.eqMediatedUnrefuted + (if eq then 1 else 0)}
        | .survived sem =>
          let s : Survivor := ⟨d.name,kind,sites,sortedThms⟩
          report := {report with survived := report.survived+1, survivors := report.survivors.push s
                                 semanticSurvivors := if sem then report.semanticSurvivors.push s else report.semanticSurvivors}
          let rule := if sem then "mutate.semantic_survivor" else "mutate.survivor"
          findings := findings.push ⟨.P1,rule,d.name,s!"{kind} (site #{sites}, {owner.name}) survived {sortedThms}"⟩
  let killed := report.killedByKernel + report.killedBySemanticEval
  let pct := if report.totalMutants == 0 then 100 else killed * 100 / report.totalMutants
  return ({report with killRatePct := pct}, findings)

def MutateReport.text (m : MutateReport) : String := Id.run do
  let mut lines := #[s!"Kernel mutation | {m.totalMutants} mutants | {m.killedByKernel} kernel killed | {m.killedBySemanticEval} refuted | {m.inconclusive} inconclusive | {m.survived} survived | {m.killRatePct}% kill rate"]
  for s in m.survivors[:20] do
    lines := lines.push s!"survivor  {s.defName}  {s.mutantKind} (#{s.siteIndex})  theorems: {s.survivingTheorems}"
  if m.survivors.size > 20 then
    lines := lines.push s!"{m.survivors.size - 20} more survivors in JSON."
  return String.intercalate "\n" lines.toList

end LeanAudit.Mutate
