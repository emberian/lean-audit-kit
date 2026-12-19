import LeanAudit
import LeanAudit.Fixtures.Other.TwinsB

open Lean Meta LeanAudit

/- Run with lake env lean LeanAudit/Tests.lean. The fixtures stay out of the
library import graph, including the deliberately untrusted declarations. -/
namespace AuditSeeds

def duplicate : Nat → Nat
  | 0 => 0
  | n+1 => match duplicate n with
    | 0 => duplicate n
    | m => m+1

def alternatives (b : Bool) : Nat → Nat
  | 0 => 0
  | n+1 => if b then alternatives b n else alternatives b n + 1

def different (b : Bool) : Nat → Nat
  | 0 => 0
  | n+1 => different b n + different (!b) n

def once : Nat → Nat
  | 0 => 0
  | n+1 => let x := once n; x+x

def tail : Nat → Nat
  | 0 => 0
  | n+1 => tail n

@[noinline] def unitWork : Nat → Nat
  | 0 => 0
  | n+1 => unitWork n + n

@[noinline] def squareWork : Nat → Nat
  | 0 => 0
  | n+1 => unitWork n + squareWork n

def unwindWork : Nat → Nat
  | 0 => 0
  | n+1 => unwindWork n + unitWork n

def cubeWork : Nat → Nat
  | 0 => 0
  | n+1 => squareWork n + cubeWork n

def fixedWork : Nat → Nat
  | 0 => 0
  | n+1 => unitWork 3 + fixedWork n

def snoc (xs : List Nat) := xs ++ [1]
def many (xs : List Nat) := xs ++ [1,2]
def scan (xs : List Nat) := xs.any (· > 2)
def helper (xs : List Nat) := scan xs
def search (xs : List Nat) : Nat → Bool
  | 0 => false
  | n+1 => if helper xs then true else search xs n
def recursiveAppend (xs : List Nat) : Nat → List Nat
  | 0 => []
  | n+1 => List.append xs (recursiveAppend xs n)
def folded (xs : List Nat) := xs.foldl (fun acc x => acc ++ [x]) ([] : List Nat)
def bytes (xs : List ByteArray) := xs.foldl (fun acc x => acc ++ x) ByteArray.empty
def convert (xs : Array (Array Nat)) := xs.foldl (fun n x => n+x.toList.length) 0
def lookups (xs : List Nat) : Nat := Id.run do
  let find := fun x => xs.find? (· == x)
  let mut r := 0
  for x in xs do
    if xs.contains x && xs.elem x && (find x).isSome then r := r+1
  return r
def outside (xs : List Nat) := xs.foldl (· + ·) (if xs.contains 1 then 1 else 0)
def linear (xs : List Nat) := xs.foldl (· + ·) 0

structure Row where
  a : Nat
  b : Nat
def keepRow (x : Row) (n : Nat) := ({x with b := n}, x)
def editRow (x : Row) (n : Nat) := {x with b := n}
def preserve (xs : Array Nat) (x : Nat) := (xs.push x, xs)
def own (xs : Array Nat) (x : Nat) := xs.push x
def keepBytes (xs : ByteArray) (x : UInt8) := (xs.push x, xs)
def keepMap (m : Std.HashMap Nat Nat) (x : Nat) := (m.insert x x, m)
def keepSet (xs : Array Nat) (n : Nat) (h : n < xs.size) := (xs.set n n h, xs)
def ownSet (xs : Array Nat) (n : Nat) (h : n < xs.size) := xs.set n n h

theorem identity (P : Prop) : P → P := fun h => h
theorem higher (P Q : Prop) : (P → Q) → (P → Q) := fun h => h
theorem impossible (P : Prop) (h : False) : P := False.elim h
theorem unused (_h : True) : 0 = 0 := rfl
theorem good (P Q : Prop) (h : P ∧ Q) : Q := h.2
theorem inst [Nonempty Nat] : True := True.intro
theorem kernel : 2+2 = 4 := rfl
theorem nativeSeed : (List.range 4).length = 4 := by native_decide
axiom seedAxiom : True
theorem indirect : True := seedAxiom
theorem usesCustom : True := indirect
#guard_msgs (drop warning) in
theorem hole : True := sorryAx True false
theorem allow (a b : Prop) (h : a ↔ b) : a = b := propext h

end AuditSeeds

namespace LeanAudit.Tests

private def expect (label : String) (fs : Findings) (rules : List String) : MetaM Unit := do
  let got := fs.toList.map (·.rule)
  unless got.mergeSort == rules.mergeSort do
    throwError "{label}: expected {rules}, got {got}\n{render fs}"

private def check (mode : Mode) (n : Name) (rules : List String) : MetaM Report := do
  let r ← audit { only := some n } mode
  unless r.errors.isEmpty && r.definitions + r.irBodies + r.proofs.size > 0 do
    throwError "{n}: missing coverage or errors {r.errors}"
  expect (toString n) r.findings rules
  return r

open AuditSeeds in
private def checkAlgo : MetaM Unit := do
  let dup ← check .algo ``duplicate ["algo.duplicate"]
  unless dup.findings[0]!.severity == .P2 do throwError "IR sharing not accounted for"
  for n in #[``alternatives, ``different, ``once, ``tail, ``many, ``scan, ``outside, ``linear] do
    discard <| check .algo n []
  discard <| check .algo ``List.any []
  discard <| check .algo ``snoc ["algo.snoc"]
  let loop := "algo.linearInLoop"
  for (n, op) in #[(``search, "AuditSeeds.helper → AuditSeeds.scan → List.any"),
                   (``recursiveAppend, "List.append"), (``bytes, "ByteArray.append"),
                   (``convert, "Array.toList")] do
    let r ← check .algo n [loop]
    unless r.findings[0]!.detail.contains op do throwError "{n}: missing {op}"
  discard <| check .algo ``folded [loop, "algo.snoc"]
  let r ← check .algo ``lookups [loop, loop, loop]
  for op in ["List.contains", "List.elem", "List.find?"] do
    unless r.findings.any (·.detail.contains op) do throwError "missing {op}"

open AuditSeeds in
private def checkProofs : MetaM Unit := do
  for n in #[``good, ``inst, ``kernel] do discard <| check .proofs n []
  for (n, rule) in #[(``identity, "spec.identity"), (``higher, "spec.identity"), (``impossible, "spec.false"),
      (``unused, "spec.unused"), (``nativeSeed, "trust.native"), (``hole, "trust.sorry")] do
    discard <| check .proofs n [rule]
  let custom ← check .proofs ``usesCustom ["trust.custom"]
  unless custom.proofs[0]!.axioms == #[``seedAxiom] do throwError "inexact transitive dependencies"
  let ok ← check .proofs ``allow []
  unless ok.proofs[0]!.axioms == #[`propext] do throwError "missing allowed axiom"
  expect "allowed" (ProofHealth.trust `test #[`propext, `Classical.choice, `Quot.sound]) []
  expect "old native" (ProofHealth.trust `test #[`Lean.ofReduceBool]) ["trust.native"]
  -- Build a valid shared proof of a nested conjunction. Each iteration
  -- duplicates both the proposition and its proof in the unshared tree.
  let mut ty := mkConst `True
  let mut p := mkConst `True.intro
  for _ in [:20] do
    p := mkApp4 (mkConst `And.intro) ty ty p p
    ty := mkApp2 (mkConst `And) ty ty
  unless (← inferType p) == ty do throwError "invalid conjunction proof"
  let m := ProofHealth.measure p 50000
  unless m.capped && m.tree == 50000 && m.dag < 200 do throwError "bad DAG/tree counts"
  expect "duplication" (ProofHealth.footprint `test m) ["proof.duplication"]
  let tiny := ProofHealth.measure (mkApp (mkConst `id) (mkConst `id)) 3
  unless tiny == ⟨2,3,false⟩ do throwError "sharing or cap boundary incorrect"
  expect "small" (ProofHealth.footprint `test tiny) []
  let mut chain := mkConst `Nat.zero
  for _ in [:10000] do chain := mkApp (mkConst `Nat.succ) chain
  let refl := mkApp2 (mkConst `Eq.refl [.succ .zero]) (mkConst `Nat) chain
  expect "default large" (ProofHealth.footprint `test (ProofHealth.measure refl)) ["proof.large"]
  let big ← audit { only := some ``good } .proofs { largeDag := 5 }
  expect "large" big.findings ["proof.large"]

open AuditSeeds in
private def checkCompiled : MetaM Unit := do
  for n in #[``preserve, ``keepRow, ``keepBytes, ``keepMap, ``keepSet] do
    discard <| check .fbip n ["ir.sharing"]
  for n in #[``own, ``ownSet, ``editRow, ``tail] do discard <| check .fbip n []
  discard <| check .fbip ``duplicate ["ir.nonTail"]

open Lean.IR

private def ir (b : FnBody) (ls : IRFbip.Layouts := {}) : Findings :=
  IRFbip.inspect (.fdecl `example #[] .object b ⟨none, 3, 20⟩) ls

private def checkIR : MetaM Unit := do
  let ci : CtorInfo := ⟨`Prod.mk, 0, 2, 0, 0⟩
  let x : VarId := ⟨1⟩
  let y : VarId := ⟨2⟩
  let z : VarId := ⟨3⟩
  let ls : IRFbip.Layouts := ({} : IRFbip.Layouts).insert x ci
  let args := #[Arg.var ⟨4⟩, Arg.var ⟨5⟩]
  let alloc := FnBody.vdecl y .object (.ctor ci args) (.ret (.var y))
  let miss := FnBody.dec x 1 false false alloc
  expect "parameter" (ir miss ls) ["ir.reuse"]
  expect "binding" (ir (.vdecl x .object (.ctor ci args) miss)) ["ir.reuse"]
  expect "unknown" (ir miss) []
  expect "incompatible" (ir miss (ls.insert x { ci with ssize := 1 })) []
  expect "reset/reuse" (ir (.vdecl z .object (.reset 2 x)
    (.vdecl y .object (.reuse z ci false args) (.ret (.var y)))) ls) []
  expect "siblings" (ir (.case `Bool z .uint8 #[
    .ctor ⟨`Bool.true,1,0,0,0⟩ (.dec x 1 false false (.ret .erased)), .default alloc]) ls) []
  let j : JoinPointId := ⟨1⟩
  let jump := FnBody.jmp j #[]
  let churn := fun k => FnBody.vdecl x .object (.pap `Nat.add #[.var ⟨5⟩])
    (.vdecl y .object (.box .uint64 ⟨4⟩) (.vdecl z .uint64 (.unbox y) k))
  let hits := ["ir.pap", "ir.box", "ir.unbox"]
  let cyclic := ir (.jdecl j #[] (churn jump) jump)
  expect "cycle" cyclic hits
  unless cyclic.any (·.detail.contains "loop-invariant") do throwError "lost invariant"
  expect "one-shot" (ir (.jdecl j #[] (churn (.ret (.var y))) jump)) []
  expect "preheader" (ir (.jdecl j #[] jump (churn jump))) []
  expect "exit" (ir (.jdecl j #[] (.case `Bool ⟨7⟩ .uint8 #[
    .ctor ⟨`Bool.true,1,0,0,0⟩ jump, .default (churn (.ret (.var y)))]) jump)) []
  expect "two blocks" (ir (.jdecl j #[] (.jdecl ⟨2⟩ #[] (churn jump) (.jmp ⟨2⟩ #[])) jump)) hits
  let tailCall := FnBody.vdecl ⟨9⟩ .object (.fap `example args) (.ret (.var ⟨9⟩))
  expect "tail" (ir tailCall) []
  expect "tail loop" (ir (churn tailCall)) hits


private def body (fn : Name) (b : FnBody) : Decl :=
  .fdecl fn #[⟨⟨1⟩, false, .object⟩] .object b ⟨none, 3, 20⟩

private def checkPaths : MetaM Unit := do
  let x : VarId := ⟨1⟩
  let t : VarId := ⟨2⟩
  let ret := FnBody.ret (.var t)
  let call := fun n y k => FnBody.vdecl ⟨3⟩ .object (.fap n #[.var y]) k
  let branches := fun b c => FnBody.case `List x .object #[
    .ctor ⟨`List.cons, 1, 2, 0, 0⟩ b, .default c]
  let scan := body `walk (branches (.vdecl t .object (.proj 1 x) (call `walk t ret)) ret)
  let via := fun k => body `via (.jdecl ⟨1⟩ #[] (call `walk x ret) k)
  let jump := FnBody.jmp ⟨1⟩ #[]
  let loop := call `outer x ret
  let hot := call `via x loop
  let inspect := fun b k =>
    Compiled.analyze #[(`Base,scan),(`Mid,via k),(`Main,body `outer b)] (· == `outer)
  let good := inspect hot jump
  unless good.rescans.size == 1 && good.rescans[0]!.unchangedOnAllDirectSelfCalls &&
      good.rescans[0]!.path.map (·.owner) == #[`Main,`Mid,`Base] do
    throwError "missing cross-module scan through captured join parameter"
  let mixed := inspect (branches hot (call `outer t ret)) jump
  unless mixed.rescans.size == 1 && !mixed.rescans[0]!.unchangedOnAllDirectSelfCalls do
    throwError "failed to distinguish path-local stability"
  for r in #[inspect hot ret, inspect (branches (call `via x ret) loop) jump,
        inspect (call `via x (call `outer t ret)) jump, inspect (call `via t loop) jump] do
    unless r.rescans.isEmpty do throwError "infeasible or changing scan: {r.text}"
  let wrapper := body `push (.vdecl t .object (.fap `Array.push #[.erased,.var x,.var ⟨4⟩]) ret)
  let pack := FnBody.vdecl ⟨5⟩ .object (.ctor ⟨`Prod.mk,0,2,0,0⟩ #[.var x,.var ⟨3⟩]) (.ret (.var ⟨5⟩))
  let keep := fun a k => FnBody.inc a 1 false false (call `push x k)
  let ev := fun b => Compiled.analyze #[(`Base,wrapper),(`Main,body `caller b)] (· == `caller)
  let pos := ev (keep x pack)
  unless pos.retained.size == 1 && pos.retained[0]!.calls == #[`push,`Array.push] do
    throwError "missing retained receiver through wrapper"
  for b in #[keep t pack, keep x ret, call `push x pack] do
    unless (ev b).retained.isEmpty do throwError "unwitnessed sharing"

open AuditSeeds in
private def checkCosts : MetaM Unit := do
  for (n,degree) in #[(``squareWork,2),(``unwindWork,2),(``cubeWork,3),(``search,2)] do
    let r ← audit { only := some n } .algo
    unless r.costs.any (·.degree == degree) do
      throwError "expected degree {degree} in {n}, got {r.text}"
  for n in #[``unitWork,``fixedWork,``linear,``outside,``tail] do
    let r ← audit { only := some n } .algo
    unless r.costs.isEmpty do throwError "unexpected cost in {n}: {r.text}"
  let x : VarId := ⟨1⟩
  let j : JoinPointId := ⟨1⟩
  let k : JoinPointId := ⟨2⟩
  let jump := FnBody.jmp j #[]
  let inner := FnBody.jmp k #[]
  let branch := fun a b => FnBody.case `Bool x .uint8 #[.ctor ⟨`Bool.true,1,0,0,0⟩ a,.default b]
  let ret := FnBody.ret (.var x)
  let nested := body `nested (.jdecl j #[] (branch (.jdecl k #[] (branch inner jump) inner) ret) jump)
  let call := fun f b => FnBody.vdecl ⟨7⟩ .object (.fap f #[.var x]) b
  let a := body `a (branch (call `b ret) ret)
  let b := body `b (call `a ret)
  let c := body `c (branch (call `a (call `c ret)) ret)
  let exitOnly := body `exitOnly (branch (call `a ret) (call `exitOnly ret))
  let boxed := body `a (.vdecl ⟨6⟩ .object (.box .uint64 ⟨5⟩) (call `b ret))
  let mutualInfo := Cost.inspect #[boxed,b] (fun _ => none)
  expect "mutual loop" (IRFbip.inspect boxed (info := mutualInfo.roots[`a]?)) ["ir.box"]
  -- The first slot bounds the inner recursion. A dynamic second slot
  -- alone must not make this fixed-size inner loop count.
  let spin := Decl.fdecl `spin #[⟨x,false,.object⟩,⟨⟨2⟩,false,.object⟩] .object
    (branch (.vdecl ⟨3⟩ .object (.fap `spin #[.var x,.var ⟨2⟩]) ret) ret) ⟨none,3,20⟩
  let fixed := body `fixed (branch (.vdecl ⟨4⟩ .tagged (.lit (.num 3))
    (.vdecl ⟨5⟩ .object (.fap `spin #[.var ⟨4⟩,.var x]) (call `fixed ret))) ret)
  unless (Cost.analyze #[fixed,spin] (fun _ => none)).isEmpty do throwError "literal guard counted"
  let resume := body `resume (call `a (.vdecl ⟨8⟩ .object (.proj 0 ⟨7⟩)
    (.vdecl ⟨9⟩ .object (.fap `resume #[.var ⟨8⟩]) ret)))
  let resumed := Cost.analyze #[a,b,resume] (fun _ => none)
  unless resumed.size == 1 && resumed[0]!.feedback do throwError "missing result feedback"
  let costs := Cost.analyze #[nested,a,b,c,exitOnly] (fun _ => none)
  unless costs.map (·.decl) == #[`c,`nested] && costs.all (·.degree == 2) do
    throwError "bad mutual or join costs {costs.map (·.text)}"

private def checkOwnership : MetaM Unit := do
  let x : VarId := ⟨1⟩
  let y : VarId := ⟨2⟩
  let z : VarId := ⟨3⟩
  let j : JoinPointId := ⟨1⟩
  let ci : CtorInfo := ⟨`Prod.mk,0,2,0,0⟩
  let jump := FnBody.jmp j #[.var x]
  let keep := FnBody.vdecl ⟨5⟩ .object (.ctor ci #[.var y,.var z]) (.ret (.var ⟨5⟩))
  let update := FnBody.vdecl z .object (.fap `Array.push #[.erased,.var y,.var ⟨4⟩]) keep
  let join := fun b => IRFbip.inspect (body `join (.jdecl j #[⟨y,false,.object⟩] update b))
  let inc := fun b => FnBody.inc x 1 false false b
  let split := fun a b => FnBody.case `Bool ⟨8⟩ .uint8 #[.ctor ⟨`Bool.true,1,0,0,0⟩ a,.default b]
  let hit := join (inc (.vdecl ⟨6⟩ .uint8 (.lit (.num 0)) (split jump jump)))
  expect "increment across branches and jump" hit ["ir.sharing"]
  unless hit[0]!.detail.contains s!"inc {x}" && hit[0]!.detail.contains s!"receiver {y}" do
    throwError "lost increment origin"
  expect "mixed paths" (join (split (inc jump) jump)) []
  expect "balanced" (join (inc (.dec x 1 false false jump))) []
  expect "persistent" (join (.inc x 1 false true jump)) []
  let again := FnBody.jmp j #[]
  let loop := fun b => IRFbip.inspect (body `loop (.jdecl j #[] b again))
  let alloc := fun k => FnBody.vdecl y .object (.ctor ci #[.var x,.var x]) k
  let proj := fun k => FnBody.vdecl z .object (.proj 0 y) k
  let dispatch := fun k => FnBody.vdecl y .object (.fap `Lean.Elab.Tactic.evalTactic #[.var x]) k
  expect "repeated tactic" (loop (dispatch again)) ["ir.evalTactic"]
  expect "single tactic" (ir (dispatch (.ret (.var y)))) []
  expect "short lived" (loop (alloc (proj (.dec y 1 false false again)))) ["ir.deforest"]
  expect "escapes" (loop (alloc (proj (.vdecl ⟨7⟩ .object (.fap `save #[.var y]) again)))) []
  let capture := FnBody.vdecl y .object (.pap `f #[.var x]) keep
  expect "one shot capture" (IRFbip.inspect (body `f capture)) []
  let closure := loop (.vdecl y .object (.pap `f #[.var x])
    (.vdecl z .object (.ctor ci #[.var y,.var x]) again))
  expect "live capture" closure ["ir.liveCapture"]
  unless closure[0]!.detail.contains "stored" do throwError "lost closure escape"
  expect "tail modulo cons" (ir (.vdecl y .object (.fap `example #[.var x]) keep)) ["ir.tailModuloCons"]

private def checkGraph : MetaM Unit := do
  let g : Graph.Imports := .ofList [(`Top,#[`L,`R,`Short]),(`L,#[`Base]),(`R,#[`Base]),
    (`Base,#[]),(`Short,#[]),(`Side,#[`Solo]),(`Solo,#[])]
  let .ok s := Graph.analyze g #[`Top] | throwError "diamond rejected"
  unless s.nodes.size == 5 && s.nodes[0]!.name == `Base && s.nodes[0]!.dependents == 3 &&
      s.nodes.any (fun n => n.name == `Short && n.slack == 1) &&
      s.longestChain.size == 3 && s.outsideTips == #[`Side] && s.outside.size == 2 do
    throwError "bad critical path, slack or diamond double count"
  let .ok two := Graph.analyze (g.insert `Side #[`Solo,`Absent]) #[`Top,`Side]
    | throwError "multiple entries rejected"
  unless two.missing == #[`Absent] && two.outside.isEmpty do throwError "lost missing import"
  if let .ok _ := Graph.analyze (g.insert `Base #[`Top]) #[`Top] then throwError "cycle accepted"
  if let .ok _ := Graph.analyze g #[`Absent] then throwError "unknown root accepted"

private def checkKernel : MetaM Unit := do
  let env ← getEnv
  let some (.thmInfo d) := env.find? ``AuditSeeds.good | throwError "missing seed"
  let s ← KernelProfile.measure env d
  unless s.rawHeartbeats > 0 && !(← getEnv).contains (d.name ++ `_leanAuditReplay) do
    throwError "replay missing or changed environment"
  let some (.thmInfo refl) := env.find? ``AuditSeeds.kernel | throwError "missing refl"
  unless (← KernelProfile.measure env refl).shape == "refl" do throwError "missed reflexivity"
  let mut failed := false
  try
    discard <| KernelProfile.measure env {d with value := mkConst `True.intro}
  catch _ => failed := true
  unless failed do throwError "kernel accepted invalid proof"
  let samples : Array KernelProfile.Sample := #[
    ⟨`a,`M,5,10,#[`a.b,`a.b.c],"refl"⟩, ⟨`a.b,`M,7,10,#[`a.b.c],"refl"⟩,
    ⟨`a.b.c,`M,11,10,#[],"decide"⟩, ⟨`a.unused,`M,13,10,#[],"decide"⟩]
  let clusters := KernelProfile.clusters samples
  unless clusters.size == 2 && clusters[0]!.rawHeartbeats == 24 && clusters[0]!.hottest == `a.unused &&
      clusters[1]!.rawHeartbeats == 12 do throwError "replay clustering failed"
  let groups := KernelProfile.groups samples
  unless groups.size == 2 && groups[0]!.rawHeartbeats == 23 && groups[0]!.nanos == 30 do
    throwError "nested proof group duplicated or merged by name alone"

/-- Twins over the two fixture modules, with the kit's own modules as
background for literal and vocabulary rarity. -/
private def checkTwins : MetaM Unit := do
  let env ← getEnv
  let db := Twins.scan env fun m => (`LeanAudit).isPrefixOf m && m != `LeanAudit.Tests
  let fixture := db.entries.filter fun e => (`LeanAudit.Fixtures).isPrefixOf e.module
  unless fixture.size >= 20 do throwError "fixture coverage {fixture.size}"
  -- Round trip through JSON, as databases travel between processes.
  let some db := (fromJson? (toJson db) : Except String Twins.Db).toOption | throwError "JSON round trip"
  let r := Twins.report db.entries #["fixture"]
  let missing := Twins.check r "
exact TwinA.helper TwinB.triple
exact TwinA.user TwinB.total
homonym `Tmpl` TwinA.Tmpl TwinB.Tmpl
skeleton `compile` TwinA TwinB sound pos
restated TwinA.Op.eval TwinB.Kind.sym TwinB.Kind.lower
statement TwinA.sum_twice TwinB.sum_again
affinity LeanAudit.Fixtures.TwinsA LeanAudit.Fixtures.Other.TwinsB"
  unless missing.isEmpty do throwError "twins not flagged: {missing}\n{r.markdown}"
  -- The checker itself must refuse an expectation nothing satisfies.
  if (Twins.check r "exact TwinA.unrelated TwinB.unrelated2").isEmpty then throwError "checker accepts anything"
  -- Clean controls: unrelated bodies and the derived instances stay out.
  for f in r.findings do
    for m in f.members do
      let n := toString m.name
      if n.endsWith "unrelated" || n.endsWith "unrelated2" || (n.splitOn "instRepr").length > 1 then
        throwError "control {n} flagged in {f.text}"
  -- Accrual: a baseline without `TwinB.triple` sees the helper cluster as new,
  -- and a rerun against itself sees nothing.
  let base := Twins.report (db.entries.filter (·.name != `TwinB.triple)) #["base"]
  let some base := (fromJson? (toJson base) : Except String Twins.Report).toOption | throwError "report JSON"
  let cs := Twins.accrual base r
  unless cs.any (fun c => c.status == "new" && c.added.contains `TwinB.triple) do
    throwError "accrual missed the new twin: {cs.map (·.finding.title)}"
  unless (Twins.accrual r r).isEmpty do throwError "accrual against itself"
  -- The restated split agrees on operations for the semantic pair.
  let some split := r.findings.find? (·.cls == "restated") | throwError "no split"
  unless (split.evidence.splitOn "agree 100%").length > 1 do throwError "split agreement: {split.evidence}"

set_option maxHeartbeats 2000000 in
run_meta do
  checkAlgo
  checkProofs
  checkCompiled
  checkIR
  checkPaths
  checkCosts
  checkOwnership
  checkGraph
  checkKernel
  checkTwins
  logInfo "LeanAudit self-tests passed"

end LeanAudit.Tests

-- Exercise resolution, command elaboration and rendering on local declarations.
#guard_msgs (drop info) in
#audit_fbip AuditSeeds.preserve
#guard_msgs (drop info) in
#audit_algo AuditSeeds.duplicate
#guard_msgs (drop info) in
#audit_proofs AuditSeeds.good
#guard_msgs (drop info) in
#audit_ns "AuditSeeds.own"
