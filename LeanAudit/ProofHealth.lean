import LeanAudit.Common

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

end LeanAudit.ProofHealth
