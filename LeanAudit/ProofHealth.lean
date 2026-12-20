import LeanAudit.Probe
import LeanAudit.KernelBarriers
import LeanAudit.SpecCoverage

open Lean Meta

namespace LeanAudit.ProofHealth

structure Limits where
  cap : Nat := 1000000
  largeDag : Nat := 10000
  minTree : Nat := 10000
  ratio : Nat := 25
  deriving Inhabited, ToJson

structure Metrics where
  dag : Nat
  tree : Nat
  capped : Bool
  deriving Inhabited, ToJson, BEq

structure Record where
  decl : Name
  metrics : Metrics
  axioms : Array Name
  deriving Inhabited, ToJson

private def children : Expr → List Expr
  | .app f x => [f, x]
  | .lam _ t b _ | .forallE _ t b _ => [t, b]
  | .letE _ t v b _ => [t, v, b]
  | .mdata _ b | .proj _ _ b => [b]
  | _ => []

/-- Postorder dynamic programming. Count each structural node once but charge
each incoming edge the full subtree cost, saturating one past the cap. -/
def measure (root : Expr) (cap := 1000000) : Metrics := Id.run do
  let mut sizes : ExprMap Nat := {}
  let mut stack := [(root, false)]
  let mut dag := 0
  while let (e, visited) :: rest := stack do
    stack := rest
    if sizes.contains e then continue
    let cs := children e
    if visited || cs.isEmpty then
      let n := cs.foldl (fun k c => min (cap+1) (k + sizes[c]!)) 1
      sizes := sizes.insert e n
      dag := dag + 1
    else
      stack := cs.foldl (fun s c => (c, false) :: s) ((e, true) :: stack)
  let n := sizes[root]!
  return ⟨dag, min n cap, n > cap⟩

def footprint (n : Name) (m : Metrics) (limits : Limits := {}) : Findings := Id.run do
  let mut fs := #[]
  let detail := s!"{m.dag} DAG nodes, {if m.capped then ">" else ""}{m.tree} tree nodes"
  if m.dag >= limits.largeDag then fs := fs.push ⟨.P1, "proof.large", n, detail⟩
  if m.tree >= limits.minTree && m.tree >= limits.ratio * m.dag then
    fs := fs.push ⟨.P2, "proof.duplication", n, detail⟩
  return fs

private def native (a : Name) : Bool :=
  a == `Lean.ofReduceBool || a == `Lean.ofReduceNat ||
    a.components.contains `native_decide

def trust (n : Name) (axs : Array Name) : Findings := Id.run do
  let mut fs := #[]
  for a in axs do
    if [`propext, `Classical.choice, `Quot.sound].contains a then continue
    let (sev, rule) := if a == `sorryAx then (Severity.P0, "trust.sorry")
      else if native a then (.P1, "trust.native") else (.P0, "trust.custom")
    fs := fs.push ⟨sev, rule, n, s!"depends on {a}"⟩
  return fs

/-- Open signature and proof with identical locals. Beta applying also covers
eta-short proofs. A dependency in later binder types counts as a use. -/
def specification (d : TheoremVal) : MetaM Findings :=
  forallTelescope d.type fun xs goal => do
    let proof := d.value.beta xs
    let mut fs := #[]
    for i in [:xs.size] do
      let x := xs[i]!
      let localDecl ← x.fvarId!.getDecl
      let t := localDecl.type.consumeMData
      if localDecl.binderInfo.isInstImplicit || !(← isProp t) then continue
      let label := s!"premise {i+1} ({localDecl.userName})"
      let repeats ← if t.isForall then do
          let residual ← mkForallFVars (xs.extract (i+1) xs.size) goal
          pure (t == residual.consumeMData || t == goal.consumeMData)
        else pure (t == goal.consumeMData)
      if repeats then
        fs := fs.push ⟨.P1, "spec.identity", d.name, s!"{label} repeats the conclusion"⟩
      if t.isConstOf `False then
        fs := fs.push ⟨.P1, "spec.false", d.name, s!"{label} is False"⟩
      if proof.containsFVar x.fvarId! || goal.containsFVar x.fvarId! then continue
      let mut dependent := false
      for y in xs.extract (i+1) xs.size do
        if (← inferType y).containsFVar x.fvarId! then dependent := true
      if !dependent then
        fs := fs.push ⟨.P2, "spec.unused", d.name, s!"{label} absent from proof and remaining signature"⟩
    return fs

def audit (d : TheoremVal) (limits : Limits := {}) : MetaM (Record × Findings) := do
  let m := measure d.value limits.cap
  let axs := (← collectAxioms d.name).qsort Name.lt
  return (⟨d.name, m, axs⟩, footprint d.name m limits ++ trust d.name axs ++ (← specification d))

private def isSoundnessName (n : Name) : Bool :=
  match privateToUserName n with
  | .str _ s =>
    s.endsWith "_sound" || s.endsWith "_complete" || s.endsWith "_equiv" ||
    s.endsWith "_noninterference" || s.endsWith "_refines"
  | _ => false

private def literalEmpty (x size : Expr) (p : Expr) : Bool := Id.run do
  let some (_, a, b) := p.eq? | return false
  for (u,v) in [(a,b),(b,a)] do
    if u != x && u != size then continue
    if v.rawNatLit? == some 0 || (v.isAppOfArity `OfNat.ofNat 3 &&
        v.getAppArgs[1]!.rawNatLit? == some 0) || v == mkStrLit "" ||
        [`List.nil,`ByteArray.empty,`Array.empty,`EmptyCollection.emptyCollection].contains
          (v.getAppFn.constName?.getD .anonymous) then return true
    if v.isAppOf `List.toArray && v.appArg!.isAppOf `List.nil then return true
  return false

private def measureOf? (x t : Expr) : MetaM (Option Expr) := do
  match t.getAppFn.constName? with
  | some `Nat | some `UInt64 | some `BitVec => return some x
  | some `ByteArray => return some (mkApp (mkConst `ByteArray.size) x)
  | some `Array => return some (← mkAppM `Array.size #[x])
  | some `String => return some (← mkAppM `String.length #[x])
  | some `List => return some (← mkAppM `List.length #[x])
  | _ => return none

private def zeroBytes (x size : Expr) : MetaM Expr :=
  withLocalDeclD `k (mkConst `Nat) fun k => do
    withLocalDeclD `h (← mkLT k size) fun h => do
      let byte := mkApp (← mkAppM `GetElem.getElem #[x,k]) h
      mkForallFVars #[k,h] (← mkEq byte (← mkNumeral (mkConst `UInt8) 0))

private def conditional (env : Environment) (name : Name) (xs : Array Expr)
    (ps : Array Expr) (goal : Expr) : MetaM Findings := do
  let probe := fun (target : Expr) (cap : Nat) => do
    let t ← mkForallFVars xs target
    return (← Probe.prove? t (← `(tactic| grind)) cap (Probe.expand env t)).isSome
  if ← probe (mkConst `False) 60000 then
    return #[⟨.P0,"spec.vacuous_cone",name,"joint premises imply False"⟩]
  let mut fs := #[]
  for x in xs do
    let ld ← x.fvarId!.getDecl
    unless (ps.push goal).any (·.containsFVar x.fvarId!) do continue
    let some size ← measureOf? x ld.type | continue
    if ps.any (literalEmpty x size) then continue
    let zero ← mkNumeral (← inferType size) 0
    let empty ← mkEq size zero
    if ← probe empty 60000 then
      fs := fs.push ⟨.P1,"spec.domain_collapse",name,s!"premises force {(← ppExpr empty).pretty}"⟩
    else if ld.type.isConstOf `ByteArray then
      -- Instantiating both universal memory hypotheses takes more than
      -- a scalar contradiction. Give this specific probe a separate cap.
      if ← probe (← zeroBytes x size) 240000 then
        fs := fs.push ⟨.P1,"spec.domain_collapse",name,s!"premises force every byte of {ld.userName} to zero"⟩
  return fs

private partial def trivial (env : Environment) (e : Expr) : Bool :=
  let t := Probe.expand env e
  if t.isAppOfArity `Exists 2 then
    let pred := t.appArg!
    pred.isLambda && trivial env pred.bindingBody!
  else
    [`True,`Or,`And,`Eq,`LE.le,`LT.lt,`GE.ge,`GT.gt].contains (t.getAppFn.constName?.getD .anonymous)
    && t.getUsedConstants.all fun c =>
      !Probe.project env c && [`True,`False,`Or,`And,`Eq,`Not,`Ne,`LE,`LT,`GE,`GT,`Nat,`Int,
        `Bool,`OfNat,`HAdd,`HSub,`HMul,`instHAdd,`instHSub,`instHMul,`instOfNatNat,`instAddNat,
        `instSubNat,`instMulNat,`instLTNat,`instLENat].contains c.getRoot

private abbrev Field := Name × Nat
private structure Fields where
  labels : Array (Field × Name) := #[]
  projs : Std.HashMap Name Field := {}
  types : NameSet := {}

private def fieldsFor (env : Environment) (ns : Array Name) : Fields := Id.run do
  let mut fs : Fields := {}
  for n in ns do
    let some (.inductInfo iv) := env.find? n | continue
    if isClass env n || isPrivateName n || Twins.hidden env n then continue
    fs := {fs with types := fs.types.insert n}
    for ctor in iv.ctors do
      let some (.ctorInfo cv) := env.find? ctor | continue
      for i in [:cv.numFields] do
        let key := (ctor,i)
        if let some info := getStructureInfo? env n then
          let some f := info.fieldNames[i]? | continue
          let some fi := info.fieldInfo.find? (·.fieldName == f) | continue
          if fi.subobject?.isSome then continue
          fs := {fs with labels := fs.labels.push (key,n ++ f), projs := fs.projs.insert fi.projFn key}
        else
          fs := {fs with labels := fs.labels.push (key,ctor ++ Name.mkSimple s!"field{i}")}
  return fs

private def peel (e : Expr) (k : Nat) : Expr := Id.run do
  let mut b := e.consumeMData
  for _ in [:k] do
    if !b.isLambda && !b.isForall then break
    b := b.bindingBody!.consumeMData
  return b

private abbrev Uses := Std.HashSet Field

/-- Pattern result types encode the mapping from constructor slots to
alternative binders, including reordered or nested patterns. -/
private partial def patternUses (env : Environment) (fs : Fields) (pat body : Expr)
    (used : Uses) : Uses := Id.run do
  let some n := pat.getAppFn.constName? | return used
  let some (.ctorInfo cv) := env.find? n | return used
  let mut used := used
  for i in [:cv.numFields] do
    let some arg := pat.getAppArgs[cv.numParams+i]? | continue
    if let .bvar idx := arg then
      if fs.types.contains cv.induct && body.hasLooseBVar idx then used := used.insert (n,i)
    else
      used := patternUses env fs arg body used
  return used

private def eliminations (env : Environment) (fs : Fields) (e : Expr) (used : Uses) : Uses := Id.run do
  let some n := e.getAppFn.constName? | return used
  let mut used := used
  if let some info := Meta.getMatcherInfoCore? env n then
    let some ci := env.find? n | return used
    let start := info.numParams + 1 + info.numDiscrs
    let args := e.getAppArgs
    if args.size < start + info.numAlts then return used
    let mut ty := peel ci.type start
    for i in [:info.numAlts] do
      if !ty.isForall then break
      let arm := ty.bindingDomain!
      let body := peel args[start+i]! arm.getForallArity
      for pat in arm.getForallBody.getAppArgs do
        used := patternUses env fs pat body used
      ty := ty.bindingBody!
  else if fs.types.contains n.getPrefix && [`rec,`casesOn,`recOn].any (fun k => n == n.getPrefix ++ k) then
    let some (.inductInfo iv) := env.find? n.getPrefix | return used
    let start := iv.numParams + 1 + (if n == iv.name ++ `rec then 0 else iv.numIndices + 1)
    for ctor in iv.ctors, i in [:iv.ctors.length] do
      let some (.ctorInfo cv) := env.find? ctor | continue
      let some arm := e.getAppArgs[start+i]? | continue
      let body := peel arm cv.numFields
      for j in [:cv.numFields] do
        if body.hasLooseBVar (cv.numFields-1-j) then used := used.insert (ctor,j)
  return used

/-- Scan proof/value applications, never counting a mere constant reference
as discharge. Opening the caller's data binders keeps inner hypothetical
proofs distinguishable from actual applications. -/
private def scan (env : Environment) (fs : Fields) (e : Expr)
    (wantsFields : Bool) (arities : Std.HashMap Name Nat) (used : Uses) (called : NameSet) :
    Uses × NameSet := Id.run do
  let mut todo := [e]
  let mut seen : ExprSet := {}
  let mut used := used
  let mut called := called
  while let x :: rest := todo do
    todo := rest
    if seen.contains x then continue
    seen := seen.insert x
    if x.isApp then
      if let some n := x.getAppFn.constName? then
        if let some arity := arities[n]? then
          if x.getAppNumArgs >= arity && !x.hasLooseBVars && !x.hasSorry then called := called.insert n
      if wantsFields then used := eliminations env fs x used
      todo := x.getAppFn :: x.getAppArgs.toList ++ todo
    else
      if wantsFields then
        match x with
        | .const n _ => if let some key := fs.projs[n]? then used := used.insert key
        | .proj n i _ =>
          if fs.types.contains n then
            if let some (.inductInfo iv) := env.find? n then used := used.insert (iv.ctors.head!,i)
        | _ => pure ()
      todo := children x ++ todo
  return (used,called)

def auditScope (env : Environment) (decls : Array Name) (single := false) : MetaM Findings := do
  let mut findings ← SpecCoverage.auditScope env decls
  findings := findings ++ (← KernelBarriers.auditScope env decls)
  if single then return findings
  let fields := fieldsFor env decls
  let mut arities : Std.HashMap Name Nat := {}
  let mut seeds : Std.HashSet Nat := {}
  for n in decls do
    if isPrivateName n || Twins.hidden env n then continue
    if let some idx := env.getModuleIdxFor? n then seeds := seeds.insert idx.toNat
    let some (.thmInfo d) := env.find? n | continue
    let (arity, issues) ← withCurrHeartbeats <| forallTelescope d.type fun xs goal => do
      let mut ps := #[]
      let mut arity := 0
      for x in xs, i in [:xs.size] do
        let ld ← x.fvarId!.getDecl
        if ld.binderInfo.isExplicit && (← isProp ld.type) then
          ps := ps.push ld.type
          arity := i+1
      let mut issues : Findings := #[]
      if xs.isEmpty && isSoundnessName n then
        issues := issues.push ⟨.P2,"spec.closed_seed",n,"0 binders on soundness-named theorem"⟩
      if xs.isEmpty && (Probe.expand env goal).isAppOf `Exists && trivial env goal then
        issues := issues.push ⟨.P1,"spec.trivial_witness",n,"closed existential over elementary facts without project behavior"⟩
      if !ps.isEmpty then issues := issues ++ (← conditional env n xs ps goal)
      return (arity,issues)
    findings := findings ++ issues
    if arity > 0 then arities := arities.insert n arity
  let mut used : Uses := {}
  let mut called : NameSet := {}
  let mut names := env.constants.map₂.toList.toArray.map Prod.fst
  for idx in Probe.dependentModules env seeds do names := names ++ env.header.moduleData[idx]!.constNames
  for n in names do
    -- The elaborator moves closed proofs in data definitions to _proof_i.
    let extracted := match n with
      | .str _ s => s.startsWith "_proof_"
      | _ => false
    if Twins.hidden env n && !extracted then continue
    let some ci := env.find? n | continue
    let some value := ci.value? (allowOpaque := true) | continue
    let checkFields := !fields.labels.isEmpty && (ci.isTheorem || Probe.predicate env n)
    let caller := !arities.isEmpty && value.getUsedConstants.any arities.contains
    if checkFields then
      (used,called) := scan env fields ci.type true {} used called
    if caller then
      (used,called) ← withCurrHeartbeats <| forallTelescope ci.type fun xs _ => do
        let closed ← xs.allM fun x => do return !(← isProp (← inferType x))
        return scan env fields (value.beta xs) checkFields (if closed then arities else {}) used called
    else if checkFields then
      (used,called) := scan env fields value true {} used called
  for (key,label) in fields.labels do
    if !used.contains key then
      findings := findings.push ⟨.P1,"spec.wallpaper",label,"payload never used by a projection or elimination in a specification or theorem"⟩
  for n in decls do
    if arities.contains n && !called.contains n then
      findings := findings.push ⟨.P2,"spec.unwitnessed_premises",n,"no direct discharge in a caller without propositional premises"⟩
  return findings

end LeanAudit.ProofHealth
