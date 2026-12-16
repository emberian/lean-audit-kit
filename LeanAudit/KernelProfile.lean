import LeanAudit.Common

open Lean

namespace LeanAudit.KernelProfile

structure Sample where
  decl : Name
  moduleName : Name
  rawHeartbeats : Nat
  nanos : Nat
  nestedRefs : Array Name := #[]
  shape : String := "other"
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

end LeanAudit.KernelProfile
