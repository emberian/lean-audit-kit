import LeanAudit.Common

open Lean Meta

namespace LeanAudit.AlgoPathology

structure Site where
  op : Name
  loop : Option Name := none
  deriving Inhabited, BEq

structure Summary where
  sites : Array Site := #[]
  calls : Array Expr := #[]
  duplicate : Bool := false
  singleton : Bool := false
  deriving Inhabited

/-- Alternatives contribute possible calls to their parent but never witness
duplication with one another. A scrutinee is sequential with every alternative. -/
private def merge (s t : Summary) (exclusive := false) : Summary := {
  sites := t.sites.foldl (fun a x => if a.contains x then a else a.push x) s.sites
  calls := t.calls.foldl (fun a x => if a.contains x then a else a.push x) s.calls
  duplicate := s.duplicate || t.duplicate || (!exclusive && t.calls.any s.calls.contains)
  singleton := s.singleton || t.singleton
}

private def operations := [`List.append, `List.find?, `List.any, `List.contains, `List.elem,
  `ByteArray.append, `Array.toList]

private def operation (n : Name) (args : Array Expr) : Name := Id.run do
  if n == `HAppend.hAppend || n == `Append.append then
    if let some t := args[0]? then
      if t.isAppOf `List then return `List.append
      if t.isConstOf `ByteArray then return `ByteArray.append
  return n

private def singleton (e : Expr) : Bool :=
  e.isAppOfArity `List.cons 3 && e.appArg!.isAppOfArity `List.nil 1

private def callback? (n : Name) : Option Nat :=
  if n == `ForIn.forIn then some 7
  else if n == `List.foldl || n == `Array.foldl then some 2
  else none

private structure Context where
  decl : Name
  arity : Nat
  loop : Option Name := none
  closures : Std.HashMap FVarId Summary := {}

private def inLoop (s : Summary) (loop : Option Name) : Summary :=
  { s with sites := s.sites.map fun site => { site with loop := site.loop <|> loop } }

/-- Work on maximal applications, preserving occurrences rather than DAG
deduplicating. Open binders so the same de Bruijn index at two depths cannot
make unrelated arguments compare equal. -/
private partial def walk (ctx : Context) (e : Expr) : MetaM Summary := do
  match e.consumeMData with
  | .lam n t b bi =>
    withLocalDecl n bi t fun x => walk ctx (b.instantiate1 x)
  | .letE n t v b _ =>
    let sv ← if (← isProp t) then pure {} else walk ctx v
    withLetDecl n t v fun x => do
      if v.consumeMData.isLambda then
        walk {ctx with closures := ctx.closures.insert x.fvarId! sv} (b.instantiate1 x)
      else return merge sv (← walk ctx (b.instantiate1 x))
  | .proj _ _ v => walk ctx v
  | .fvar id => return inLoop (ctx.closures.getD id {}) ctx.loop
  | a@(.app ..) =>
    let fn := a.getAppFn.consumeMData
    let args := a.getAppArgs
    let n := fn.constName?.getD .anonymous
    let mut s : Summary := {}
    if n == ctx.decl && args.size >= ctx.arity then
      let call := mkAppN fn (args.extract 0 ctx.arity)
      s := { s with calls := #[call] }
    if let some m ← matchMatcherApp? a then
      for d in m.discrs do s := merge s (← walk ctx d)
      let mut branches := {}
      for alt in m.alts do branches := merge branches (← walk ctx alt) true
      s := merge s branches
      for r in m.remaining do s := merge s (← walk ctx r)
      return s
    if (n == `ite || n == `dite) && args.size >= 5 then
      let cond ← walk ctx args[1]!
      let branches := merge (← walk ctx args[3]!) (← walk ctx args[4]!) true
      s := merge cond branches
      for x in args.extract 5 args.size do s := merge s (← walk ctx x)
      return s
    let op := operation n args
    let env ← getEnv
    if n != ctx.decl && (operations.contains op || (!n.isAnonymous &&
        env.getModuleIdxFor? n == env.getModuleIdxFor? ctx.decl)) then
      let arity := ((env.find? n).map (·.type.getForallArity)).getD 0
      if args.size >= arity then
        s := { s with sites := #[⟨op, ctx.loop⟩], singleton := op == `List.append && args.back?.any (singleton ·.consumeMData) }
    if !fn.isConst then s := merge s (← walk ctx fn)
    for i in [:args.size] do
      let arg := args[i]!
      if arg.isForall || arg.isSort then continue
      if arg.isApp && (← isProof arg) then continue
      let child := if callback? n == some i then {ctx with loop := some n} else ctx
      s := merge s (← walk child arg)
    return s
  | _ => return {}

/-- Kernel recursion is often encoded by brecOn or WellFounded.fix.
Use Lean's typed unfolding equality to recover the original call sites. -/
def summarize (d : DefinitionVal) : MetaM Summary := do
  let recDef ← isRecursiveDefinition d.name
  let ctx : Context := { decl := d.name, arity := d.type.getForallArity, loop := if recDef then some d.name else none }
  if recDef then
    if let some u ← getUnfoldEqnFor? d.name then
      return ← forallTelescope (← getConstInfo u).type fun _ body => do
        let some (_, lhs, rhs) := body.eq? | throwError "expected equation for {d.name}"
        walk { ctx with arity := lhs.getAppNumArgs } rhs
  walk ctx d.value

abbrev Index := Std.HashMap Name Summary

/-- Follow local helpers from each hot call site. A breadth-first search gives
one shortest witness per operation and callee, even for cyclic call graphs. -/
def findings (index : Index) (n : Name) : Findings := Id.run do
  let some s := index[n]? | return #[]
  let mut fs : Findings := #[]
  if s.duplicate then
    fs := fs.push ⟨.P0, "algo.duplicate", n, "identical recursive applications on a common syntactic path, exponential risk before optimization"⟩
  if s.singleton then
    fs := fs.push ⟨.P2, "algo.snoc", n, "List.append with singleton RHS traverses the left list"⟩
  let mut queue : Array (Site × List Name) := #[]
  for site in s.sites do
    if site.loop.isSome then queue := queue.push (site, [])
  let mut seen : Std.HashSet (Name × Name × Name) := {}
  let mut i := 0
  while i < queue.size do
    let (site, path) := queue[i]!
    i := i + 1
    let loop := site.loop.getD n
    let linear := operations.contains site.op
    let key := (loop, site.op, if linear then path.headD n else .anonymous)
    if seen.contains key then continue
    seen := seen.insert key
    if linear then
      let steps := (site.op :: path).reverse.map fun p => toString (privateToUserName p)
      let desc := if loop == n then "recursion" else toString loop
      fs := fs.push ⟨.P1, "algo.linearInLoop", n, s!"{desc} → {String.intercalate " → " steps}"⟩
    else if site.op != n then
      if let some callee := index[site.op]? then
        for inner in callee.sites do
          queue := queue.push ({ inner with loop := some loop }, site.op :: path)
  return fs

def executable (env : Environment) (d : DefinitionVal) : MetaM Bool := do
  -- The compiler clones recursive bodies under this auxiliary name.
  if d.name == d.name.getPrefix ++ `_unsafe_rec && env.contains d.name.getPrefix then return false
  if isNoncomputable env d.name || isAuxRecursor env d.name || (← isMatcher d.name) then return false
  if (← isProp d.type) then return false
  return !d.type.getForallBody.isSort

end LeanAudit.AlgoPathology
