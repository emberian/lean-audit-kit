import LeanAudit.Probe

/-!
What a theorem statement says once project predicates are opened: alternatives
that hold by counting, premises that counting refutes, conclusions that repeat
a premise or a record field, and inputs that no part of the statement can see.
Also the compiler overrides a project declares. Everything is read from the
declarations; no tactic runs, so a whole project takes minutes.
-/

open Lean Meta

namespace LeanAudit.Statements

/-! ## Reading statements -/

/-- A project `Prop`-valued definition that is not recursive. -/
private def plain (env : Environment) (c : Name) : Bool :=
  Probe.predicate env c && !recExt.isTagged env c

private partial def openHead (env : Environment) (e : Expr) : Expr := Id.run do
  let e := e.consumeMData.headBeta
  let .const c ls := e.getAppFn | return e
  unless plain env c do return e
  let some (.defnInfo d) := env.find? c | return e
  unless d.levelParams.length == ls.length do return e
  return openHead env ((d.value.instantiateLevelParams d.levelParams ls).beta e.getAppArgs)

private partial def splitAnd (e : Expr) : List Expr :=
  let c := e.consumeMData
  if c.isAppOfArity ``And 2 then splitAnd (c.getArg! 0) ++ splitAnd (c.getArg! 1) else [c]

private partial def splitOr (e : Expr) : List Expr :=
  let c := e.consumeMData
  if c.isAppOfArity ``Or 2 then splitOr (c.getArg! 0) ++ splitOr (c.getArg! 1) else [c]

private def notArg? (e : Expr) : Option Expr :=
  let c := e.consumeMData
  if c.isAppOfArity ``Not 1 then some (c.getArg! 0)
  else match c with
    | .forallE _ d b _ => if b.consumeMData.isConstOf ``False then some d else none
    | _ => none

private def headName (e : Expr) : String :=
  match e.consumeMData.getAppFn.constName? with
  | some n => toString (privateToUserName n)
  | none => "∃ …"

/-! ## Collisions nobody located -/

/-- `a ≠ b`, `¬(a = a' ∧ b = b')`, or a disjunction of these. -/
private partial def saysDistinct (e : Expr) : Bool :=
  let c := e.consumeMData
  if c.isAppOfArity ``Ne 3 then true
  else if c.isAppOfArity ``Or 2 then saysDistinct (c.getArg! 0) && saysDistinct (c.getArg! 1)
  else match notArg? c with
    | some a => (splitAnd a).all (·.isAppOfArity ``Eq 3)
    | none => false

/-- Every conjunct is an equation or an inequality between bound inputs. One
more conjunct, such as membership in a list of hashed inputs, locates it. -/
private def judge (xs : Array Expr) (conjs : List Expr) : Bool :=
  let binds (t : Expr) := xs.any fun x => t.containsFVar x.fvarId!
  let equation (c : Expr) := c.isAppOfArity ``Eq 3 && binds (c.getArg! 1) && binds (c.getArg! 2)
  conjs.all (fun c => saysDistinct c || equation c) && conjs.any saysDistinct && conjs.any equation

/-- Does `e` say only that some two distinct inputs have one image? For a
function into a smaller type that holds by counting. -/
partial def freeCollision (env : Environment) (e : Expr) : MetaM Bool := do
  let e := openHead env e
  if e.isAppOfArity ``Or 2 then
    return (← freeCollision env (e.getArg! 0)) || (← freeCollision env (e.getArg! 1))
  if e.isAppOfArity ``Exists 2 then return ← open_ #[] e
  if e.isAppOfArity ``Nonempty 1 then
    let t := (e.getArg! 0).consumeMData
    let some s := t.getAppFn.constName? | return false
    let some info := getStructureInfo? env s | return false
    unless Probe.project env s do return false
    let ctor := getStructureCtor env s
    unless ctor.numParams == t.getAppNumArgs && info.fieldNames.size == ctor.numFields do return false
    let ty := ctor.type.instantiateLevelParams ctor.levelParams t.getAppFn.constLevels!
    return ← forallTelescope (← instantiateForall ty t.getAppArgs) fun xs _ => do
      let conjs ← xs.toList.filterMapM fun x => do
        let t ← inferType x
        return if ← isProp t then some t else none
      return judge xs conjs
  return false
where
  open_ (xs : Array Expr) (e : Expr) : MetaM Bool := do
    let e := e.consumeMData.headBeta
    unless e.isAppOfArity ``Exists 2 do return judge xs (splitAnd e)
    withLocalDeclD `x (e.getArg! 0) fun x => open_ (xs.push x) ((e.getArg! 1).beta #[x])

private def unlocated (env : Environment) (xs : Array Expr) (goal : Expr) : MetaM (Option String) := do
  for c in splitAnd goal do
    let alts := splitOr c
    if alts.length < 2 then continue
    for a in alts do
      if ← freeCollision env a then
        return some s!"concludes `… ∨ {headName a}`: some collision exists by counting, so the alternative holds whatever the rest says"
  for x in xs do
    let some a := notArg? (← inferType x) | continue
    if ← freeCollision env a then
      return some s!"assumes `¬ {headName a}`, that no collision exists at all"
  return none

/-! ## Injectivity that counting refutes -/

private def unbounded := 10 ^ 9

/-- Bits held by a type of words and records of words. -/
partial def bitsOf (ty : Expr) : MetaM (Option Nat) := do
  let ty ← whnfR ty
  let some c := ty.getAppFn.constName? | return none
  if [``Nat, ``Int, ``List, ``Array, ``String, ``ByteArray].contains c then return some unbounded
  if c == ``Bool then return some 1
  if c == ``UInt8 then return some 8
  if c == ``UInt16 then return some 16
  if c == ``UInt32 then return some 32
  if c == ``UInt64 then return some 64
  if ty.isAppOfArity ``BitVec 1 then return (← whnf (ty.getArg! 0)).rawNatLit?
  if ty.isAppOfArity ``Prod 2 then
    let some a ← bitsOf (ty.getArg! 0) | return none
    let some b ← bitsOf (ty.getArg! 1) | return none
    return some (min unbounded (a + b))
  let env ← getEnv
  if (getStructureInfo? env c).isNone then
    let some ty' ← unfoldDefinition? ty | return none
    return ← bitsOf ty'
  let ctor := getStructureCtor env c
  unless ctor.numParams == ty.getAppNumArgs do return none
  let ctorTy := ctor.type.instantiateLevelParams ctor.levelParams ty.getAppFn.constLevels!
  forallTelescope (← instantiateForall ctorTy ty.getAppArgs) fun xs _ => do
    let mut total := 0
    for x in xs do
      let t ← inferType x
      if t.hasFVar || (← isProp t) then return none
      let some b ← bitsOf t | return none
      total := total + b
    return some (min unbounded total)

/-- Domain and codomain of `∀ x y, f x = f y → x = y`. -/
private def injective? (env : Environment) (ty : Expr) : MetaM (Option (Expr × Expr)) := do
  let p := openHead env ty
  if p.isAppOfArity `Function.Injective 3 then return some (p.getArg! 0, p.getArg! 1)
  unless p.isForall do return none
  forallTelescope p fun ys concl => do
    unless ys.size == 3 && concl.isAppOfArity ``Eq 3 do return none
    let h ← inferType ys[2]!
    unless h.isAppOfArity ``Eq 3 && concl.getArg! 1 == ys[0]! && concl.getArg! 2 == ys[1]! do return none
    unless h.getArg! 1 == (h.getArg! 2).replaceFVar ys[1]! ys[0]! do return none
    let cod := h.getArg! 0
    if ys.any fun y => cod.containsFVar y.fvarId! then return none
    return some (concl.getArg! 0, cod)

private def falseInjectivity (env : Environment) (xs : Array Expr) : MetaM (Option String) := do
  for x in xs do
    let some (dom, cod) ← injective? env (← inferType x) | continue
    let some a ← bitsOf dom | continue
    let some b ← bitsOf cod | continue
    if a > b then
      let size := if a == unbounded then "an infinite type" else s!"{a} bits"
      return some s!"assumes an injection from {size} into {b} bits"
  return none

/-! ## Conclusions already handed over -/

/-- A term's own proposition, its conjuncts and the fields of a record. -/
private partial def atoms (env : Environment) (tm : Expr) (label : String) (fuel : Nat) :
    MetaM (Array (Expr × String)) := do
  if fuel == 0 then return #[]
  let ty ← instantiateMVars (← inferType tm)
  let tyR ← whnfR ty
  let mut out := #[]
  if ← isProp ty then out := out.push (ty, label)
  if tyR.isAppOfArity ``And 2 then
    out := out ++ (← atoms env (← mkAppM ``And.left #[tm]) label (fuel - 1))
    out := out ++ (← atoms env (← mkAppM ``And.right #[tm]) label (fuel - 1))
  else if let some s := tyR.getAppFn.constName? then
    if (getStructureInfo? env s).isSome && !isClass env s then
      for f in getStructureFields env s do
        let some p ← observing? (mkProjection tm f) | continue
        out := out ++ (← atoms env p s!"field `{f}` of {label}" (fuel - 1))
  return out

/-- Equal up to project predicates, or a plain instance of a quantified atom. -/
private def restates (env : Environment) (atom goal : Expr) : MetaM Bool := do
  if atom == goal then return true
  let a := Probe.expand env atom
  let g := Probe.expand env goal
  if a == g then return true
  if atom.isForall then
    withoutModifyingState do
      let (ms, _, body) ← forallMetaTelescope atom
      if ← ms.anyM fun m => do isProp (← inferType m) then return false
      withReducible <| isDefEqGuarded body goal
  else if a.isForall || g.isForall then return false
  else withoutModifyingState <| withReducible <| isDefEqGuarded a g

private def restated (env : Environment) (xs : Array Expr) (goal : Expr) : MetaM (Option String) := do
  let goals := splitAnd goal
  if goals.any fun c => c.isConstOf ``False || c.isConstOf ``True then return none
  -- A law of plain logic, `P ∧ Q → Q`, is allowed to be one.
  let types ← xs.mapM fun x => inferType x
  unless (types.push goal).any fun t => t.getUsedConstants.any (Probe.project env) do return none
  let mut held := #[]
  for x in xs do
    let ld ← x.fvarId!.getDecl
    unless ld.binderInfo.isInstImplicit do
      held := held ++ (← atoms env x s!"`{ld.userName}`" 3)
  if held.isEmpty || held.size > 96 then return none
  let mut labels := #[]
  for c in goals do
    let some (_, label) ← held.findM? fun (a, _) => restates env a c | return none
    labels := labels.push label
  return some s!"concludes what it is handed: {", ".intercalate labels.toList}"

/-! ## Definitions that ignore their input -/

private def dataArg (x : Expr) : MetaM Bool := do
  let ld ← x.fvarId!.getDecl
  if ld.binderInfo.isInstImplicit then return false
  if ld.type.isConstOf ``Unit || ld.type.isConstOf ``PUnit then return false
  if ← isProp ld.type then return false
  return !(← isTypeFormer x)

private structure Shape where
  /-- Per leading argument: neither a type, a proof nor an instance. -/
  data : Array Bool
  args : Array FVarId
  types : Array Expr
  body : Expr
  /-- The value binds every argument of its type. -/
  full : Bool

private def shape (d : DefinitionVal) : MetaM Shape :=
  lambdaTelescope d.value fun xs body => do
    let data ← xs.mapM dataArg
    let types ← xs.mapM fun x => return (← x.fvarId!.getDecl).type
    return { data, args := xs.map (·.fvarId!), types, body, full := xs.size == d.type.getForallArity }

private abbrev Dead := Std.HashMap Name (Array Bool)

private partial def liveM (dead : Dead) (x : FVarId) (e : Expr) : StateM ExprSet Bool := do
  if !e.hasFVar || (← get).contains e then return false
  let r ← match e with
    | .fvar y => pure (x == y)
    | .app .. =>
      let flags := (e.getAppFn.constName?.bind (dead[·]?)).getD #[]
      if ← liveM dead x e.getAppFn then return true
      let args := e.getAppArgs
      (Array.range args.size).anyM fun i =>
        if flags.getD i false then pure false else liveM dead x args[i]!
    | .lam _ t b _ | .forallE _ t b _ => liveM dead x t <||> liveM dead x b
    | .letE _ t v b _ => liveM dead x t <||> liveM dead x v <||> liveM dead x b
    | .mdata _ b | .proj _ _ b => liveM dead x b
    | _ => pure false
  unless r do modify (·.insert e)
  return r

private def live (dead : Dead) (x : FVarId) (e : Expr) : Bool := (liveM dead x e).run' {}

/-- An argument is dead when the body only passes it to dead arguments. Six
rounds; stopping early leaves arguments live and reports less. -/
private def deadTable (shapes : Std.HashMap Name Shape) : Dead := Id.run do
  let mut dead : Dead := shapes.fold (fun m n s => m.insert n (Array.replicate s.data.size false)) {}
  for _ in [:6] do
    let mut changed := false
    for (n, s) in shapes do
      let cur := dead[n]!
      let mut next := cur
      for i in [:s.args.size] do
        if cur[i]! || !s.data[i]! then continue
        let x := s.args[i]!
        let typed := (s.types.extract (i + 1) s.types.size).any (·.containsFVar x)
        if !typed && !live dead x s.body then
          next := next.set! i true
          changed := true
      dead := dead.insert n next
    if !changed then break
  return dead

private partial def triviallyTrue (e : Expr) : Bool :=
  let c := e.consumeMData
  if c.isConstOf ``True then true
  else if c.isAppOfArity ``And 2 then triviallyTrue (c.getArg! 0) && triviallyTrue (c.getArg! 1)
  else if c.isAppOfArity ``Eq 3 then c.getArg! 1 == c.getArg! 2
  else if c.isAppOfArity ``Iff 2 then c.getArg! 0 == c.getArg! 1
  else match c with
    | .forallE _ _ b _ => triviallyTrue b
    | _ => false

private partial def sides (e : Expr) : List (Expr × Expr) :=
  let c := e.consumeMData
  if c.isAppOfArity ``And 2 then sides (c.getArg! 0) ++ sides (c.getArg! 1)
  else if c.isAppOfArity ``Eq 3 || c.isAppOfArity ``Ne 3 then [(c.getArg! 1, c.getArg! 2)]
  else if c.isAppOfArity ``Iff 2 then [(c.getArg! 0, c.getArg! 1)]
  else if [``LE.le, ``LT.lt, ``GE.ge, ``GT.gt].any (c.isAppOfArity · 4) then [(c.getArg! 2, c.getArg! 3)]
  else []

/-- Every quantified input is dead in the statement, or both sides of a relation
ignore one they share. A single dead parameter kept for a common signature
is not reported while other inputs are live. -/
private def ignored (dead : Dead) (xs : Array Expr) (goal : Expr) : MetaM (Option String) := do
  let stmt := (← xs.mapM fun x => return (← x.fvarId!.getDecl).type).push goal
  let mut occurring := 0
  let mut gone := #[]
  for i in [:xs.size] do
    let x := xs[i]!
    unless ← dataArg x do continue
    let later := stmt.extract (i + 1) stmt.size
    unless later.any (·.containsFVar x.fvarId!) do continue
    occurring := occurring + 1
    unless later.any (live dead x.fvarId!) do gone := gone.push x
  let names ← gone.mapM fun x => return s!"`{(← x.fvarId!.getDecl).userName}`"
  if occurring > 0 && gone.size == occurring then
    return some s!"quantifies over {", ".intercalate names.toList}, on which nothing in the statement depends"
  for (x, n) in gone.zip names do
    if (sides goal).any fun (l, r) => l.containsFVar x.fvarId! && r.containsFVar x.fvarId! then
      return some s!"relates two terms that both ignore {n}"
  return none

/-! ## Scope passes -/

private def theorems (env : Environment) (dead : Dead) (n : Name) (d : TheoremVal) : MetaM Findings :=
  forallTelescope d.type fun xs goal => do
    let mut fs : Findings := #[]
    if d.type.getUsedConstants.any (Probe.project env) && triviallyTrue goal then
      fs := fs.push ⟨.P1, "spec.true_conclusion", n, "the conclusion holds by its form"⟩
    let checks : List (Severity × String × MetaM (Option String)) :=
      [(.P0, "spec.unlocated_collision", unlocated env xs goal),
       (.P0, "spec.false_injectivity", falseInjectivity env xs),
       (.P1, "spec.restated_premise", restated env xs goal),
       (.P1, "spec.ignored_input", ignored dead xs goal)]
    for (sev, rule, run) in checks do
      -- One theorem that reduces a compiler in its type must not stop the scan.
      let r ← tryCatchRuntimeEx (Probe.bounded 20000000 run) fun _ => return none
      if let some detail := r then fs := fs.push ⟨sev, rule, n, detail⟩
    return fs

/-- `T.ctorIdx` carries a generated `implemented_by` since Lean 4.37. -/
private def generated (env : Environment) (n impl : Name) : Bool :=
  impl.isInternalDetail && (Twins.hidden env n || match n with
    | .str p "ctorIdx" => env.contains p
    | _ => false)

/-- An `implemented_by` or `extern` body has no equation the kernel checks. A
`csimp` rewrite is an equality theorem, so its axioms are what is trusted. -/
private def overrides (env : Environment) (n : Name) (csimp : NameSet) : MetaM Findings := do
  let mut fs := #[]
  if let some impl := Compiler.getImplementedBy? env n then
    unless generated env n impl do
      fs := fs.push ⟨.P1, "trust.implemented_by", n, s!"runs {impl}, which no theorem equates with it"⟩
  if isExtern env n then
    fs := fs.push ⟨.P1, "trust.extern", n, "runs foreign code, which no theorem describes"⟩
  if csimp.contains n then
    for a in ← collectAxioms n do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains a do
        fs := fs.push ⟨.P0, "trust.csimp", n, s!"rewrites compiled code by a proof from {a}"⟩
  return fs

/-- Split `xs` over `jobs` threads, each with its own elaborator state. -/
private def parallel (jobs : Nat) (xs : Array α) (f : α → MetaM Findings) : MetaM Findings := do
  let env ← getEnv
  let opts ← getOptions
  let ctx : Core.Context := { fileName := "<lean-audit>", fileMap := default, options := opts, maxRecDepth := 8192, maxHeartbeats := 0 }
  let tasks ← (Array.range jobs).mapM fun j => IO.asTask (prio := .dedicated) do
    let work : MetaM Findings := do
      let mut out := #[]
      for x in xs, i in [:xs.size] do
        if i % jobs == j then
          out := out ++ (← try withCurrHeartbeats (f x) catch _ => pure #[])
      return out
    return (← work.run'.toIO ctx { env }).1
  let mut out := #[]
  for t in tasks do out := out ++ (← IO.ofExcept t.get)
  return out

def auditScope (env : Environment) (names : Array Name) (jobs := 1) : MetaM Findings := do
  let names := names.filter fun n => Probe.project env n && !Twins.hidden env (privateToUserName n) && !env.isProjectionFn n
  -- Definitions a selected statement mentions may live in another module.
  let mut shapes : Std.HashMap Name Shape := {}
  let mut todo := names.toList
  let mut seen : NameSet := {}
  while let n :: rest := todo do
    todo := rest
    if seen.contains n || !Probe.project env n then continue
    seen := seen.insert n
    match env.find? n with
    | some (.thmInfo d) => todo := d.type.getUsedConstants.toList ++ todo
    | some (.defnInfo d) =>
      if isInstanceCore env n || Twins.hidden env (privateToUserName n) then continue
      if let some s ← observing? (withCurrHeartbeats (shape d)) then shapes := shapes.insert n s
      todo := d.value.getUsedConstants.toList ++ todo
    | _ => pure ()
  let dead := deadTable shapes
  let mut fs : Findings := #[]
  let csimp : NameSet := (Compiler.CSimp.ext.getState env).map.fold (fun s _ e => s.insert e.thmName) {}
  for n in names do
    fs := fs ++ (← overrides env n csimp)
    let some s := shapes[n]? | continue
    let some ci := env.find? n | continue
    let result := ci.type.getForallBody
    unless s.full && s.data.any id do continue
    if result.isProp && triviallyTrue s.body then
      fs := fs.push ⟨.P1, "spec.trivial_predicate", n, "holds of every input"⟩
    else if (result.isProp || result.isConstOf ``Bool) &&
        (Array.range s.data.size).all fun i => !s.data[i]! || dead[n]![i]! then
      fs := fs.push ⟨.P1, "spec.constant_checker", n, "gives one answer for every input"⟩
  let thms := names.filterMap fun n => match env.find? n with
    | some (.thmInfo d) => some (n, d)
    | _ => none
  return fs ++ (← parallel (max jobs 1) thms fun (n, d) => theorems env dead n d)

end LeanAudit.Statements
