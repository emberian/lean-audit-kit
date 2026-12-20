import LeanAudit.Probe

open Lean Meta
namespace LeanAudit.Ratchet

inductive Universe where
  | zero | succ (u : Universe) | max (a b : Universe) | imax (a b : Universe) | param (n : Name)
  deriving BEq, Inhabited, ToJson, FromJson

private def encodeLevel : Level → Universe
  | .zero => .zero
  | .succ l => .succ (encodeLevel l)
  | .max u v => .max (encodeLevel u) (encodeLevel v)
  | .imax u v => .imax (encodeLevel u) (encodeLevel v)
  | .param n => .param n
  | .mvar _ => unreachable!

private def level : Universe → Level
  | .zero => .zero
  | .succ l => .succ (level l)
  | .max u v => .max (level u) (level v)
  | .imax u v => .imax (level u) (level v)
  | .param n => .param n

/-- A closed, metadata-free DAG. References point backwards only.
No parser, macro expansion or evaluation of text supplied by a snapshot. -/
inductive Node where
  | var (i : Nat) | sort (u : Universe) | const (n : Name) (us : List Universe)
  | app (f a : Nat) | lam (t b : Nat) | pi (t b : Nat) | «let» (t v b : Nat)
  | num (n : Nat) | str (s : String) | proj (n : Name) (i b : Nat)
  deriving BEq, Inhabited, ToJson, FromJson

private structure Encoder where
  ids : ExprMap Nat := {}
  nodes : Array Node := #[]

private partial def encode (e : Expr) : StateM Encoder Nat := do
  if let some i := (← get).ids[e]? then return i
  let node ← match e with
    | .bvar i => pure (Node.var i)
    | .sort u => pure (.sort (encodeLevel u))
    | .const n ls => pure (.const n (ls.map encodeLevel))
    | .app f a => do pure (.app (← encode f) (← encode a))
    | .lam _ t b _ => do pure (.lam (← encode t) (← encode b))
    | .forallE _ t b _ => do pure (.pi (← encode t) (← encode b))
    | .letE _ t v b _ => do pure (.let (← encode t) (← encode v) (← encode b))
    | .lit (.natVal n) => pure (.num n)
    | .lit (.strVal s) => pure (.str s)
    | .proj n i b => do pure (.proj n i (← encode b))
    | .mdata _ b => return ← encode b
    | .fvar _ | .mvar _ => unreachable!
  let i := (← get).nodes.size
  modify fun s => ⟨s.ids.insert e i,s.nodes.push node⟩
  return i

private def decode (nodes : Array Node) : Option Expr := do
  let mut xs : Array Expr := #[]
  for node in nodes do
    let e ← match node with
      | .var i => pure (mkBVar i)
      | .sort u => pure (mkSort (level u))
      | .const n ls => pure (mkConst n (ls.map level))
      | .app f a => do pure (mkApp (← xs[f]?) (← xs[a]?))
      | .lam t b => do pure (.lam `x (← xs[t]?) (← xs[b]?) .default)
      | .pi t b => do pure (.forallE `x (← xs[t]?) (← xs[b]?) .default)
      | .let t v b => do pure (.letE `x (← xs[t]?) (← xs[v]?) (← xs[b]?) false)
      | .num n => pure (.lit (.natVal n))
      | .str s => pure (.lit (.strVal s))
      | .proj n i b => do pure (.proj n i (← xs[b]?))
    xs := xs.push e
  xs.back?

abbrev Cone := Array (Name × String)

/-- Track both signs independently. An invariant occurrence contributes
to both, regardless of which sign was seen first. -/
private def cones (env : Environment) (t : Expr) : Cone × Cone := Id.run do
  let mut todo := [(t,(1 : Int))]
  let mut seen : Std.HashSet (Expr × Int) := {}
  let mut neg : NameSet := {}
  let mut pos : NameSet := {}
  while let (e,p) :: rest := todo do
    todo := rest
    if seen.contains (e,p) then continue
    seen := seen.insert (e,p)
    match e with
    | .forallE _ a b _ => todo := (a,-p) :: (b,p) :: todo
    | .lam _ a b _ => todo := (a,0) :: (b,p) :: todo
    | .letE _ a v b _ => todo := (a,0) :: (b.instantiate1 v,p) :: todo
    | .proj _ _ b | .mdata _ b => todo := (b,p) :: todo
    | .app .. =>
      let fn := e.getAppFn
      -- Substitute higher-order predicate arguments before assigning signs.
      if let .const n ls := fn then
        if Probe.predicate env n then
          if let some (.defnInfo d) := env.find? n then
            if p ≤ 0 then neg := neg.insert n
            if p ≥ 0 then pos := pos.insert n
            let body := (d.value.instantiateLevelParams d.levelParams ls).beta e.getAppArgs
            todo := (body,p) :: todo
            continue
      let q := if fn.isConstOf `Not then -p else if fn.isConstOf `Eq || fn.isConstOf `Iff then 0 else p
      todo := (fn,p) :: todo
      for a in e.getAppArgs do todo := (a,q) :: todo
    | .const n _ =>
      if Probe.predicate env n then
        if p ≤ 0 then neg := neg.insert n
        if p ≥ 0 then pos := pos.insert n
        if let some (.defnInfo d) := env.find? n then todo := (d.value,p) :: todo
    | _ => pure ()
  let freeze := fun (ns : NameSet) => (ns.toArray.qsort Name.lt).filterMap fun n => do
    let some (.defnInfo d) := env.find? n | none
    let hash := mixHash (Twins.statementHash env d.levelParams d.type) (Twins.statementHash env d.levelParams d.value)
    return (n,toString hash)
  return (freeze neg,freeze pos)

/-- Freeze project predicates into the DAG. A later environment may bind
the same name to a different proposition. Kernel definitions are acyclic. -/
private def freezeType (env : Environment) (t : Expr) (params : List Name) (depth : Nat) : Array Node := Id.run do
  let mut t := t.instantiateLevelParams params ((List.range params.length).map fun i =>
    Level.param (Name.mkSimple s!"u{i}"))
  for _ in [:depth] do
    let next := t.replace fun e => do
      let .const n ls := e | none
      guard (Probe.predicate env n)
      let some (.defnInfo d) := env.find? n | none
      return d.value.instantiateLevelParams d.levelParams ls
    if next == t then break
    t := next
  return ((encode t).run {}).2.nodes

private def hashExpr (env : Environment) (lparams : List Name) (e : Expr) : String :=
  toString (Twins.statementHash env lparams e)

private def splitForallHashes (env : Environment) (lparams : List Name) (type : Expr) : Array String × String := Id.run do
  let mut cur := type.consumeMData
  let mut doms : Array String := #[]
  while let .forallE _ t b _ := cur do
    doms := doms.push (hashExpr env lparams t)
    cur := b.consumeMData
  return (doms, hashExpr env lparams cur)

structure Entry where
  name : Name
  kind : String
  typeHash : String
  typeText : String
  binders : Nat
  propPremises : Nat
  domainHashes : Array String
  conclusionHash : String
  axioms : Array Name
  negConeHashes : Cone := #[]
  posConeHashes : Cone := #[]
  negSpecHash : String := ""
  posSpecHash : String := ""
  typeExpr : Array Node := #[]
  deriving Inhabited, BEq, ToJson

-- Derived readers require even fields with structure defaults.
instance : FromJson Entry where
  fromJson? j := do
    let obj ← j.getObj?
    let getNew := fun (k : String) (fallback : Json) => obj.getD k fallback
    return {
      name := ← j.getObjValAs? Name "name"
      kind := ← j.getObjValAs? String "kind"
      typeHash := ← j.getObjValAs? String "typeHash"
      typeText := ← j.getObjValAs? String "typeText"
      binders := ← j.getObjValAs? Nat "binders"
      propPremises := ← j.getObjValAs? Nat "propPremises"
      domainHashes := ← j.getObjValAs? (Array String) "domainHashes"
      conclusionHash := ← j.getObjValAs? String "conclusionHash"
      axioms := ← j.getObjValAs? (Array Name) "axioms"
      negConeHashes := ← fromJson? (getNew "negConeHashes" (.arr #[]))
      posConeHashes := ← fromJson? (getNew "posConeHashes" (.arr #[]))
      negSpecHash := ← fromJson? (getNew "negSpecHash" (.str ""))
      posSpecHash := ← fromJson? (getNew "posSpecHash" (.str ""))
      typeExpr := ← fromJson? (getNew "typeExpr" (.arr #[]))
    }

structure Snapshot where
  leanVersion : String := Lean.versionString
  modules : Array Name := #[]
  entries : Array Entry := #[]
  deriving Inhabited, ToJson, FromJson

structure Report where
  baseEntries : Nat := 0
  curEntries : Nat := 0
  checkedTheorems : Nat := 0
  findings : Findings := #[]
  deriving Inhabited, ToJson

def Report.text (r : Report) : String := Id.run do
  let mut lines := #[s!"Statement ratchet | {r.checkedTheorems} theorems checked ({r.baseEntries} base → {r.curEntries} current) | {r.findings.size} finding(s)"]
  for f in r.findings do
    lines := lines.push (toString f)
  return String.intercalate "\n" lines.toList

def snapshotDecl (n : Name) (kind : String) (lparams : List Name) (type : Expr) : MetaM Entry := do
  let (binders, propPremises) ← forallTelescope type fun xs _ => do
    let mut props := 0
    for x in xs do
      let ld ← x.fvarId!.getDecl
      if ← isProp ld.type.consumeMData then
        props := props + 1
    return (xs.size, props)
  let env ← getEnv
  let (negConeHashes,posConeHashes) := cones env type
  let (domainHashes, conclusionHash) := splitForallHashes env lparams type
  let typeText := (← ppExpr type).pretty 200
  let axioms := (← collectAxioms n).qsort Name.lt
  return {
    name := n
    kind
    typeHash := hashExpr env lparams type
    typeText
    negConeHashes
    posConeHashes
    negSpecHash := toString (hash negConeHashes)
    posSpecHash := toString (hash posConeHashes)
    typeExpr := if kind == "theorem" then freezeType env type lparams (negConeHashes.size+posConeHashes.size) else #[]
    binders
    propPremises
    domainHashes
    conclusionHash
    axioms
  }

/-- Build a canonical statement snapshot for every public theorem and definition
in `modules` (or the current local module if `modules` is empty), filtered by `ns`. -/
def snapshot (env : Environment) (modules : Array Name) (ns : Name := .anonymous) : MetaM Snapshot := do
  let accepts := fun (n : Name) =>
    !isPrivateName n && !Twins.hidden env n && (ns.isAnonymous || ns.isPrefixOf n)
  let mut names : Array Name := #[]
  if modules.isEmpty then
    for (n, _) in env.constants.map₂.toList do
      if accepts n then names := names.push n
  else
    for m in modules do
      let some idx := env.getModuleIdx? m | throwError "module not imported: {m}"
      for n in env.header.moduleData[idx.toNat]!.constNames do
        if accepts n then names := names.push n
  names := names.qsort Name.lt
  let mut entries : Array Entry := #[]
  let mut seen : NameSet := {}
  for n in names do
    if seen.contains n then continue
    seen := seen.insert n
    match env.find? n with
    | some (.thmInfo d) =>
      entries := entries.push (← snapshotDecl n "theorem" d.levelParams d.type)
    | some (.defnInfo d) =>
      entries := entries.push (← snapshotDecl n "def" d.levelParams d.type)
    | _ => pure ()
  return { modules, entries }

/-- Compare a current snapshot against a baseline snapshot, enforcing the statement ratchet:
- `P0 [ratchet.deleted]`: public theorem missing in current build.
- `P0 [ratchet.type_changed]`: theorem statement type changed (added premises, changed domains, or changed conclusion).
- `P0 [ratchet.axiom_widened]`: new axiom entered the theorem's transitive cone. -/
def compare (base cur : Snapshot) : Report := Id.run do
  let mut curMap : Std.HashMap Name Entry := {}
  for e in cur.entries do
    curMap := curMap.insert e.name e
  let mut checked := 0
  let mut fs : Findings := #[]
  for b in base.entries do
    if b.kind != "theorem" then continue
    checked := checked + 1
    match curMap[b.name]? with
    | none =>
      fs := fs.push ⟨.P0, "ratchet.deleted", b.name,
        s!"public theorem missing in current build (was: {b.typeText})"⟩
    | some c =>
      if c.kind != "theorem" then
        fs := fs.push ⟨.P0, "ratchet.deleted", b.name,
          s!"public theorem replaced by {c.kind} (was: {b.typeText})"⟩
      else
        let legacy := b.typeExpr.isEmpty && !c.typeExpr.isEmpty
        if !legacy && b.typeHash == c.typeHash then
          for (rule,old,now) in [("ratchet.premise_def_changed",b.negConeHashes,c.negConeHashes),
              ("ratchet.post_def_changed",b.posConeHashes,c.posConeHashes)] do
            if old != now then
              let changed := ((old.filter (!now.contains ·)) ++ (now.filter (!old.contains ·))).map Prod.fst
              fs := fs.push ⟨.P0,rule,b.name,s!"predicate cone changed: {changed.toList.eraseDups}"⟩
        if if legacy then c.typeText != b.typeText else c.typeHash != b.typeHash then
          let mut reasons : Array String := #[]
          if c.propPremises > b.propPremises then
            reasons := reasons.push s!"added Prop premises ({b.propPremises} → {c.propPremises})"
          else if c.binders > b.binders then
            reasons := reasons.push s!"added binders ({b.binders} → {c.binders})"
          if c.domainHashes != b.domainHashes then
            reasons := reasons.push "changed domain types"
          if c.conclusionHash != b.conclusionHash then
            reasons := reasons.push "changed conclusion"
          let summary := if reasons.isEmpty then "statement type changed"
            else String.intercalate ", " reasons.toList
          fs := fs.push ⟨.P0, "ratchet.type_changed", b.name,
            s!"{summary} | was: {b.typeText} | now: {c.typeText}"⟩
        let addedAxioms := c.axioms.filter (!b.axioms.contains ·)
        if !addedAxioms.isEmpty then
          fs := fs.push ⟨.P0, "ratchet.axiom_widened", b.name,
            s!"new axiom(s) entered transitive cone: {addedAxioms}"⟩
  return {
    baseEntries := base.entries.size
    curEntries := cur.entries.size
    checkedTheorems := checked
    findings := rank fs
  }


private def implies (src dst : Expr) : MetaM Bool := do
  let type ← mkArrow src dst
  let tac ← `(tactic| (intro h; intros; first | (apply h <;> grind) | grind))
  return (← Probe.prove? type tac 350000).isSome

/-- Reclassify statement changes only. Axiom growth and deletions
remain independent violations, even on a strengthened statement. -/
def compareEnv (base cur : Snapshot) : MetaM Report := do
  let report := compare base cur
  let mut fs := #[]
  let mut seen : NameSet := {}
  for f in report.findings do
    unless ["ratchet.premise_def_changed","ratchet.post_def_changed","ratchet.type_changed"].contains f.rule do
      fs := fs.push f
      continue
    if seen.contains f.decl then continue
    seen := seen.insert f.decl
    let result ← Probe.isolated <| tryCatchRuntimeEx (Probe.bounded 1000000 do
      let some b := base.entries.find? (·.name == f.decl) | return none
      let some c := cur.entries.find? (·.name == f.decl) | return none
      let some old := decode b.typeExpr | return none
      let some now := decode c.typeExpr | return none
      let env ← getEnv
      for t in [old,now] do
        if t.hasLooseBVars || t.hasSorry then return none
        let .ok sort := Kernel.check env {} t | return none
        unless sort.isProp do return none
      if ← isDefEq now old then return some (none : Option Finding)
      let forward ← implies now old
      let backward ← implies old now
      if forward && !backward then
        return some (some ⟨.INFO,"ratchet.strengthened",f.decl,"proved current → baseline, reverse not established"⟩)
      return some (some ⟨.P0,"ratchet.weakened",f.decl,
        s!"strict strengthening not established (current → baseline: {forward}, reverse: {backward})"⟩))
      (fun _ => return none)
    match result with
    | some (some issue) => fs := fs.push issue
    | some none => pure ()
    | none => fs := fs.push ⟨.P0,"ratchet.weakened",f.decl,"implication unavailable, review required"⟩
  return {report with findings := rank fs}

end LeanAudit.Ratchet
