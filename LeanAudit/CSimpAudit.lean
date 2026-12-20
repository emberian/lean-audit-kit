import LeanAudit.IRFbip

/-!
Compiler substitutions and unused products in emitted IR. Keep the selected
callers separate from the environment supplying equality proofs and callee
bodies. In particular a rewrite can be imported *after* a caller was compiled.
-/

open Lean Lean.IR

namespace LeanAudit.CSimpAudit

abbrev Roots := Std.HashMap Name CFG.LoopInfo
abbrev Rewrites := Std.HashMap Name Name

def csimpMap (env : Environment) : Rewrites :=
  (Compiler.CSimp.ext.getState env).map.fold (fun m _ e =>
    m.insert e.fromDeclName e.toDeclName) {}

/-- The first `_at_` starts the specialization context. Only strip ABI
suffixes at the end of the remaining name: a worker's lifted lambda is
a distinct function. -/
private def original (n : Name) : Name :=
  stripABI ((specialized? n).getD n)
where
  specialized? : Name → Option Name
    | .str p "_at_" => specialized? p <|> some p
    | .str p _ | .num p _ => specialized? p
    | .anonymous => none
  stripABI : Name → Name
    | .str p "_redArg" | .str p "_rarg" | .str p "_boxed" => stripABI p
    | f => f

private def ownCode (defn : Name) : Name → Bool
  | .str p s => (p == defn && s.startsWith "_") || ownCode defn p
  | .num p _ => ownCode defn p
  | .anonymous => false

private def internalCall (fn target : Name) : Bool :=
  fn == target || ownCode target fn

private def callee? : FnBody → Option Name
  | .vdecl _ _ (.fap f _) _ | .vdecl _ _ (.pap f _) _ => some f
  | _ => none

/-- One diagnostic per caller and original. Ignore recursion, adapters
and fallbacks within the replacement itself. -/
def missed (rewrites : Rewrites) (fn : Name) (g : CFG.Graph)
    (source : Name → Option Name := fun _ => none) : Findings := Id.run do
  let mut seen : NameSet := {}
  let mut fs := #[]
  for i in g.order do
    let some f := callee? g.nodes[i]!.instr | continue
    let lhs := if rewrites.contains f then f else original f
    let some rhs := rewrites[lhs]? | continue
    if seen.contains lhs || internalCall fn lhs || internalCall fn rhs then continue
    seen := seen.insert lhs
    let origin := (source lhs).map (fun m => s!" {m}") |>.getD ""
    fs := fs.push ⟨.P0, "compiled.csimp_missed_caller", fn,
      s!"compiled IR still calls {lhs} instead of @[csimp] target {rhs} (missing import of @[csimp] module{origin} or caller compiled before registration)"⟩
  return fs

/-- Read the telescope in de Bruijn form. Every binder must appear in order
as a bare argument on both sides. A premise, a restricted input or even a
shared permutation would not establish this eta expansion of `@f = @g`. -/
private def equation? (ty : Lean.Expr) : Option (Name × Name) := do
  let (_, l, r) ← ty.getForallBody.eq?
  let .const f us := l.getAppFn | none
  let .const g vs := r.getAppFn | none
  guard (f != g && us == vs && us.all Level.isParam && (Std.HashSet.ofList us).size == us.length)
  let n := ty.getForallArity
  guard (l.getAppNumArgs == n && r.getAppNumArgs == n)
  let xs := l.getAppArgs
  let ys := r.getAppArgs
  for i in [:n] do
    let x := mkBVar (n-1-i)
    guard (xs[i]!.consumeMData == x && ys[i]!.consumeMData == x)
  return (f, g)

private def testScope : Name → Bool
  | .str p s => s == "Test" || s == "Tests" || testScope p
  | .num p _ => testScope p
  | .anonymous => false

private def executable (env : Environment) (bodies : NameSet) (n : Name) : Bool :=
  !isPrivateName n && bodies.contains n && !isNoncomputable env n &&
    match env.find? n with
    | some (.defnInfo _) => true
    | _ => false

/-- Include calls from outside the reporting namespace. A boxed wrapper,
self-recursion, or a call in a test scope or main doesn't wire a sibling
into another production definition. -/
def unwired (env : Environment) (rewrites : Rewrites) (ds : Array (Name × Decl))
    (theorems : Array Name) (report : Name → Bool) (roots : Roots := {}) : Findings := Id.run do
  let bodies := ds.foldl (fun (s : NameSet) p => s.insert p.2.name) {}
  let mut candidates := #[]
  let mut targets : NameSet := {}
  for th in theorems do
    let some (.thmInfo t) := env.find? th | continue
    let some (f, g) := equation? t.type | continue
    unless report th || report f || report g do continue
    if rewrites[f]? == some g || rewrites[g]? == some f then continue
    unless executable env bodies f && executable env bodies g do continue
    candidates := candidates.push (th, f, g)
    targets := (targets.insert f).insert g
  if candidates.isEmpty then return #[]
  let mut caller : Std.HashMap Name Name := {}
  for (m, d) in ds do
    let .fdecl fn _ _ b _ := d | continue
    let user := privateToUserName fn
    if testScope m || testScope user || internalCall user `main then continue
    let cfg := match roots[fn]? with
      | some info => info.graph
      | none => CFG.build b
    for i in cfg.order do
      let some f := callee? cfg.nodes[i]!.instr | continue
      let target := if targets.contains f then f else original f
      if targets.contains target && !internalCall fn target && caller[target]?.all (Name.lt fn) then
        caller := caller.insert target fn
  -- A point-free lemma and its pointwise version can witness the same gap.
  let mut proofs : Std.HashMap (Name × Name) (Array Name) := {}
  for (th, f, g) in candidates do
    if caller.contains f == caller.contains g then continue
    let (live, unused) := if caller.contains f then (f, g) else (g, f)
    let key := (live, unused)
    proofs := proofs.insert key ((proofs.getD key #[]).push th)
  let mut fs := #[]
  for ((live, unused), ths) in proofs do
    let sorted := ths.qsort Name.lt
    let anchor := if report unused then unused else if report live then live else sorted[0]!
    let names := String.intercalate ", " (sorted.toList.map toString)
    fs := fs.push ⟨.P1, "compiled.unwired_fast_def", anchor,
      s!"{caller[live]!} calls {live}. {unused} is proved equal by {names}, but missing @[csimp] and uncalled in compiled IR"⟩
  return fs

/-! ## Independent work in returned fields -/

private abbrev Links := Std.HashMap VarId (Array VarId)

private def collectionResult (env : Environment) (fn : Name) : Bool := Id.run do
  let some ci := env.find? fn <|> env.find? (original fn) | return false
  let ty := ci.type.getForallBody
  -- A specialized monadic traversal can still have source result m (Array α).
  let ty := if ty.isApp && ty.getAppFn.isBVar && fn != original fn then ty.appArg! else ty
  let some head := ty.getAppFn.constName? | return false
  return head == ``Array || head == ``ByteArray || head == ``List

private def work (env : Environment) (inLoop : Bool) : IR.Expr → Bool
  | .ctor ci _ => ci.isRef
  | .pap .. => true
  | .fap f args => !args.isEmpty && (inLoop || collectionResult env f)
  | .ap .. | .proj .. | .uproj .. | .sproj .. => inLoop
  | _ => false

/-- Propagate each field number backwards through the definitions, including
jump arguments. Once two fields reach a variable its entire dependency cone
is shared. Each variable changes at most twice, even on a back edge. -/
private def owners (deps : Links) (seeds : List (VarId × Option Nat)) :
    Std.HashMap VarId (Option Nat) := Id.run do
  let mut owner : Std.HashMap VarId (Option Nat) := {}
  let mut todo := seeds
  while let (x, field) :: rest := todo do
    todo := rest
    let mut mark := field
    if let some old := owner[x]? then
      if old.isNone || old == field then continue
      mark := none
    owner := owner.insert x mark
    for y in deps.getD x #[] do todo := (y, mark) :: todo
  return owner

private structure Uses where
  fields : Std.HashMap VarId (Array Nat) := {}
  forwarded : Links := {}
  escapes : CFG.Vars := {}

/-- Index all reachable uses once per caller. Variables are SSA ids, so a
captured use in a join or case arm counts just like a use at fallthrough. -/
private def useIndex (g : CFG.Graph) : Uses := Id.run do
  let mut s : Uses := {}
  for i in g.order do
    let b := g.nodes[i]!.instr
    match b with
    | .vdecl _ _ (.proj j x) _ =>
      s := {s with fields := s.fields.insert x ((s.fields.getD x #[]).push j)}
    | .inc .. | .dec .. | .del .. => pure ()
    | .jmp .. =>
      for (y, a) in g.bindings i do
        if let .var x := a then
          s := {s with forwarded := s.forwarded.insert x ((s.forwarded.getD x #[]).push y)}
    | _ => for x in CFG.uses b do s := {s with escapes := s.escapes.insert x}
  return s

private def Uses.projections (s : Uses) (x : VarId) : Array Nat := Id.run do
  let mut todo := [x]
  let mut seen : CFG.Vars := {}
  let mut fields := #[]
  while let y :: rest := todo do
    todo := rest
    if seen.contains y then continue
    seen := seen.insert y
    if s.escapes.contains y then return #[]
    for j in s.fields.getD y #[] do
      if !fields.contains j then fields := fields.push j
    todo := (s.forwarded.getD y #[]).toList ++ todo
  return fields.qsort (· < ·)

private abbrev Summaries := Std.HashMap Name (Array Nat)

/-- Find constructors reaching a return, including a return through one or
more shared continuations. A join argument is an alias, not new work. -/
private def returnVars (g : CFG.Graph) (bindings : Links) : CFG.Vars := Id.run do
  let mut todo := []
  for i in g.order do
    if let .ret (.var x) := g.nodes[i]!.instr then todo := x :: todo
  let mut seen : CFG.Vars := {}
  while let x :: rest := todo do
    todo := rest
    if seen.contains x then continue
    seen := seen.insert x
    todo := (bindings.getD x #[]).toList ++ todo
  return seen

/-- Indices refer to object slots. A scalar store can depend on the same
work, so mark its operands as unavailable to any single object slot.
When a wrapper repacks an inner result, keep the inner slots distinct. -/
private def compute (env : Environment) (g : CFG.Graph)
    (summary : Name → StateM Summaries (Array Nat)) : StateM Summaries (Array Nat) := do
  let mut deps : Links := {}
  for i in g.order do
    for (x, a) in g.bindings i do
      if let .var y := a then deps := deps.insert x ((deps.getD x #[]).push y)
  let returns := returnVars g deps
  let mut seeds := []
  for i in g.order do
    let .vdecl r _ (.ctor _ args) _ := g.nodes[i]!.instr | continue
    unless returns.contains r && args.size >= 2 do continue
    for j in [:args.size] do
      if let .var y := args[j]! then seeds := (y, some j) :: seeds
  if seeds.isEmpty then return #[]
  let loops := if g.joins.isEmpty then #[] else g.loops (fun _ => false)
  let uses := useIndex g
  let mut calls : Std.HashMap VarId Name := {}
  let mut projected : Std.HashMap (VarId × Nat) VarId := {}
  let mut jobs : CFG.Vars := {}
  for i in g.order do
    match g.nodes[i]!.instr with
    | .vdecl x _ e _ =>
      deps := deps.insert x (CFG.operands e)
      if work env (!loops.isEmpty && !loops[i]!.isEmpty) e then jobs := jobs.insert x
      match e with
      | .fap f _ =>
        if !uses.escapes.contains x && !uses.forwarded.contains x then calls := calls.insert x f
      | .proj j y =>
        if calls.contains y then
          -- Projections of the same slot share its computation.
          if let some prev := projected[(y,j)]? then deps := deps.insert x #[prev]
          else projected := projected.insert (y,j) x
      | _ => pure ()
    | .uset x _ y _ | .sset x _ _ y _ _ | .set x _ (.var y) _ =>
      if returns.contains x then
        -- On a reuse branch the slot is written explicitly.
        let slot := match g.nodes[i]!.instr with
          | .set _ j _ _ => some j
          | _ => none
        seeds := (y, slot) :: seeds
      else
        deps := deps.insert x ((deps.getD x #[]).push y)
    | _ => pure ()
  let owner := owners deps seeds
  let mut fields : Std.HashSet Nat := {}
  for x in jobs do
    if let some (some j) := owner[x]? then fields := fields.insert j
  for ((y,slot), x) in projected do
    let some (some j) := owner[x]? | continue
    if !fields.contains j && (← summary calls[y]!).contains slot then fields := fields.insert j
  return fields.toArray.qsort (· < ·)

/-- Independent work visible in the body alone. -/
def computedFields (env : Environment) (g : CFG.Graph) : Array Nat :=
  (compute env g (fun _ => pure #[])).run' {}

/-- Cache the exact callee, since specializations can construct different
values. Cut recursive paths without assuming that a cycle allocates. -/
private partial def summarize (env : Environment) (roots : Roots) (resolve : Name → Option Decl)
    (fn : Name) : StateM Summaries (Array Nat) := do
  if let some fields := (← get)[fn]? then return fields
  modify (·.insert fn #[])
  let g ← match roots[fn]? with
    | some c => pure c.graph
    | none => match resolve fn with
      | some (.fdecl _ _ _ b _) => pure (CFG.build b)
      | _ => return #[]
  let fields ← compute env g (summarize env roots resolve)
  modify (·.insert fn fields)
  return fields

def deadFields (env : Environment) (roots : Roots) (resolve : Name → Option Decl) :
    Findings := Id.run do
  let mut summaries : Summaries := {}
  let mut fs := #[]
  for (fn, info) in roots do
    let g := info.graph
    let uses := useIndex g
    if uses.fields.isEmpty then continue
    for i in g.order do
      let .vdecl x _ (.fap f _) _ := g.nodes[i]!.instr | continue
      if !uses.fields.contains x && !uses.forwarded.contains x then continue
      let used := uses.projections x
      if used.isEmpty then continue
      let (fields, cache) := (summarize env roots resolve f).run summaries
      summaries := cache
      for j in fields do
        if used.contains j then continue
        fs := fs.push ⟨.P1, "ir.dead_field_alloc", fn,
          s!"{x} projects only field(s) {used.toList} of {f} and drops field #{j}, which {f} allocates/computes"⟩
  return fs

end LeanAudit.CSimpAudit
