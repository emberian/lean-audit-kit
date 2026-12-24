import LeanAudit
import LeanAudit.Fixtures.Other.TwinsB
import LeanAudit.Fixtures.Compiled

open Lean Meta LeanAudit

/- Run with lake env lean LeanAudit/Tests.lean. The fixtures stay out of the
library import graph, including the deliberately untrusted declarations. -/
namespace CompiledSeed
@[csimp] theorem redirect : @original = @replacement := rfl
def after (n : Nat) := original n + 4
theorem pointFree : @fastSum = @slowSum := rfl
end CompiledSeed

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

namespace Barriers

def scanWhile (xs : Array Nat) : Nat := Id.run do
  let mut i := 0
  while i < xs.size do i := i + 1
  return i

theorem scanWhile_nonneg (xs : Array Nat) : 0 ≤ scanWhile xs := Nat.zero_le _

def scanBounded : List Nat → Nat
  | [] => 0
  | _ :: xs => scanBounded xs + 1

theorem scanBounded_nonneg (xs : List Nat) : 0 ≤ scanBounded xs := Nat.zero_le _

partial def walkPartial (n : Nat) : Nat :=
  if n == 0 then 0 else walkPartial (n - 1)

theorem walkPartial_nonneg (n : Nat) : 0 ≤ walkPartial n := Nat.zero_le _

partial def cliHelper (n : Nat) : Nat :=
  if n == 0 then 1 else cliHelper (n - 1)

theorem proofOnly : True := (fun _ : Nat => True.intro) (cliHelper 5)

@[extern "lean_audit_test_read"] opaque readExternal : Nat → Nat
theorem readExternal_nonneg (n : Nat) : 0 ≤ readExternal n := Nat.zero_le _

@[extern "lean_audit_test_model"] def withModel (n : Nat) := n
theorem withModel_eq (n : Nat) : withModel n = n := rfl

opaque abstractOp : Nat → Nat
theorem abstractOp_nonneg (n : Nat) : 0 ≤ abstractOp n := Nat.zero_le _

def scanIO (xs : Array Nat) : IO Nat := do
  let mut i := 0
  while i < xs.size do i := i + 1
  return i

theorem io_refl (xs : Array Nat) : scanIO xs = scanIO xs := rfl

private def pipeline (xs : Array Nat) := walkPartial (scanWhile xs)
def valid (xs : Array Nat) : Prop := 0 ≤ pipeline xs
theorem viaPredicate (xs : Array Nat) : valid xs := Nat.zero_le _
private theorem privateRoot (xs : Array Nat) : valid xs := Nat.zero_le _

end Barriers

namespace ScopeV5
structure WallCfg where
  active : Nat
  unused : Bool

theorem wallCfg_active_ok (c : WallCfg) : c.active = c.active := rfl
theorem fake_sound : 1 + 1 = 2 := rfl
theorem real_sound (n : Nat) : n + 0 = n := Nat.add_zero n

def TargetPred (n : Nat) : Prop := n = n
theorem vacuous_multi (n : Nat) (_h1 : n > 10) (_h2 : n < 5) : TargetPred n := rfl

def WitnessedPred (n : Nat) : Prop := n = n
theorem witnessed_multi (n : Nat) (_h1 : n < 10) (_h2 : n > 0) : WitnessedPred n := rfl
theorem witness_WitnessedPred : WitnessedPred 3 := rfl

theorem called_multi (n : Nat) (_h1 : n > 0) (_h2 : n < 10) : n = n := rfl
theorem caller_of_called : 3 = 3 := called_multi 3 (by decide) (by decide)
end ScopeV5

namespace Coverage

class Unsupported (α : Type) where
  ok : True
class Supported (α : Type) where
  ok : True
instance : Supported Nat := ⟨trivial⟩

theorem generic (α : Type) [Unsupported α] : True := trivial
theorem wrongType [Supported Bool] : True := trivial
theorem concrete [Supported Nat] : True := trivial
theorem polymorphic (α : Type) [Supported α] : True := trivial
private theorem internal [Unsupported Nat] : True := trivial

structure Pending (n : Nat) : Type where
  law : ∀ k, n + k = k + n
structure Ready (n : Nat) : Type where
  law : ∀ k, n + k = k + n
structure Packed : Type where
  law : True
structure Data where
  value : Nat

def copy (n : Nat) (p : Pending n) : Pending n := ⟨p.law⟩
theorem assumes (n : Nat) (p : Pending n) : n + 2 = 2 + n := p.law 2
theorem justified (n : Nat) (p : Ready n) : n + 2 = 2 + n := p.law 2
theorem packedLaw (p : Packed) : True := p.law
theorem packedExists : Nonempty Packed := ⟨⟨trivial⟩⟩
theorem plain (d : Data) : d.value = d.value := rfl

structure Block where
  bytes : ByteArray
  numSlots : UInt32

def emit (b : UInt8) : Block := ⟨ByteArray.empty.push b, 1⟩
private abbrev wrap (b : UInt8) := emit b
private abbrev wrapAgain (b : UInt8) := wrap b
theorem length (b : UInt8) : (emit b).bytes.size = 1 := rfl
theorem twice (b : UInt8) : (wrapAgain b).bytes.size + (wrapAgain b).bytes.size = 2 := rfl
private theorem hidden (b : UInt8) : (emit b).bytes = ByteArray.empty.push b := rfl
def counted (b : UInt8) : Block := ⟨ByteArray.empty.push b, 1⟩
theorem slots (b : UInt8) : (counted b).numSlots = 1 := rfl

def maybeValue (n : Nat) : Option Nat := some n
theorem tag (n : Nat) : (!(maybeValue n).isNone) = true := rfl
def checked (b : UInt8) := ByteArray.empty.push b
theorem checkedSize (b : UInt8) : (checked b).size = 1 := rfl
def mixed (b : UInt8) := ByteArray.empty.push b
theorem shared (b : UInt8) :
    let a := mixed b
    a.size = 1 ∧ a = ByteArray.empty.push b := ⟨rfl, rfl⟩

inductive Op where | a | b | c | d
def dispatch : Op → Nat
  | .a => 0 | .b => 1 | .c => 2 | .d => 3
theorem first : dispatch .a = 0 := by simp [dispatch]
def selected (op : Op) : Prop := op = .b
def allowed (op : Op) : Prop := selected op
theorem second (op : Op) (h : allowed op) : dispatch op = 1 := by
  change op = .b at h
  rw [h]
  rfl

def universal : Op → Nat
  | .a => 0 | .b => 1 | .c => 2 | .d => 3
theorem bound (op : Op) : universal op < 4 := by cases op <;> decide
def tags : Op → Option Nat
  | .a => some 0 | .b => some 1 | _ => none
theorem tagOnly : (tags .a).isSome = true := rfl
end Coverage

-- Both witnesses are outside the reporting namespace.
private def readyWitness (n : Nat) : Coverage.Ready n := ⟨Nat.add_comm n⟩
theorem checkedValue (b : UInt8) : Coverage.checked b = ByteArray.empty.push b := rfl

namespace MutV5
def weakCheck (a b : Bool) : Bool := a && b
theorem weakCheck_only_a (a b : Bool) : weakCheck a b = true → a = true := by
  cases a <;> cases b <;> decide

def strongCheck (a b : Bool) : Bool := a && b
theorem strongCheck_sound (a b : Bool) : strongCheck a b = true → a = true ∧ b = true := by
  cases a <;> cases b <;> decide

def chargeCost (x fee : Nat) : Nat := x + fee
theorem chargeCost_zero_fee (x : Nat) : chargeCost x 0 = x := rfl

def spendBudget (x cost : Nat) : Nat := x - cost
theorem spendBudget_zero_cost (x : Nat) : spendBudget x 0 = x := rfl

def decStep (x : Nat) : Nat := x - 1
theorem decStep_one : decStep 1 = 0 := rfl
end MutV5

namespace BisectV5
def heavyStep (n : Nat) : Nat := n + 1
def heavyWrap (n : Nat) : Nat := heavyStep (heavyStep n)
def unusedWrap (n : Nat) : Nat := n * 2

theorem bisect_unfolded : heavyWrap 3 = 5 := rfl
theorem bisect_parametric (n : Nat) : unusedWrap n = unusedWrap n := rfl
theorem bisect_via_lemma_aux : heavyWrap 3 = 5 := rfl
theorem bisect_via_lemma : heavyWrap 3 = 5 := bisect_via_lemma_aux
end BisectV5

namespace RuntimeFreeV5
def scalarAdd (a b : UInt64) : UInt64 := a + b
def pairBox (a b : Nat) : Nat × Nat := (a, b)
end RuntimeFreeV5

namespace RatchetV5
theorem base_ok (n : Nat) : n + 0 = n := Nat.add_zero n
theorem base_weakened (n : Nat) (_h : n > 0) : n + 0 = n := Nat.add_zero n
theorem base_extra_ax (n : Nat) : n + 0 = n := by
  have _ := Classical.em True
  exact Nat.add_zero n
end RatchetV5

namespace Semantic

structure Row where
  active : Nat
  ignored : Bool

inductive Packet where
  | ok (good : Nat) (ignored : Nat)
  | err

def rowOK (r : Row) : Prop := let ⟨a,_⟩ := r; a = 0
def packetOK (p : Packet) : Prop := match p with | .ok n _ => n = 0 | .err => True

inductive Tag where
  | tagged (unused : Bool) (value : Nat)
  | missing

def tagOK (t : Tag) : Prop := Tag.casesOn t (fun _ n => n = 1) False

theorem bogus_nv : ∃ n : Nat, n = 0 ∨ n = 1 := ⟨0,Or.inl rfl⟩
abbrev Always (_ : Nat) : Prop := True ∨ False
theorem bogus_true : ∃ n, Always n := ⟨0,Or.inl trivial⟩
def step (n : Nat) := n+1
theorem real_nv : ∃ n, step n = 1 := ⟨0,rfl⟩

structure State where
  mem : Nat → UInt8

def rodataMirror (m : Nat → UInt8) (b : Nat) (a : ByteArray) : Prop :=
  ∀ k (h : k < a.size), m (b+k) = a[k]
def region (s : State) (a : ByteArray) : Prop :=
  (∀ x, x < 100 → s.mem x = 0) ∧ rodataMirror s.mem 8 a
def ChainExecSpec (s : State) (a : ByteArray) : Prop :=
  region s a ∧ a.size ≤ 92
theorem mirror (s : State) (a : ByteArray) (_h : ChainExecSpec s a) : True := trivial
theorem spill (s : State) (a : ByteArray) (_h : region s a) : True := trivial
def Bad (n : Nat) := n < 3 ∧ n > 4
theorem impossible (n : Nat) (_ : Bad n) : True := trivial
def Settlement (delay : Nat) := 3 + delay ≤ 3
theorem delayed_settlement (delay : Nat) (_ : Settlement delay) : True := trivial
theorem explicitZero (n : Nat) (_ : n = 0) : True := trivial
theorem nondegenerate (n : Nat) (_ : n ≤ 4) : True := trivial
namespace Domains
theorem empty (a : Array Nat) (_ : a = #[]) : True := trivial
theorem emptyList (a : List Nat) (_ : a = []) : True := trivial
theorem emptyBytes (a : ByteArray) (_ : a = ByteArray.empty) : True := trivial
theorem emptyStr (a : String) (_ : a = "") : True := trivial
theorem arr (a : Array Nat) (_ : a.size ≤ 0) : True := trivial
theorem list (a : List Nat) (_ : a.length ≤ 0) : True := trivial
theorem str (a : String) (_ : a.length ≤ 0) : True := trivial
theorem bytes (a : ByteArray) (_ : a.size ≤ 0) : True := trivial
theorem uni (a : UInt64) (_ : a ≤ 0) : True := trivial
theorem bits (a : BitVec 32) (_ : a ≤ 0) : True := trivial
end Domains

theorem forwarded (n : Nat) (_h : n > 5) : True := trivial
theorem forwarding (n : Nat) (h : n > 5) : True := forwarded n h
theorem dormant (n : Nat) (_h : n > 2) : True := trivial
def fromDef : Subtype (fun _ : Nat => True) := ⟨5,dormant 5 (by decide)⟩

@[noinline] def allocDemo (x : Nat) := (x,x)
@[runtime_free] def rootDemo (x : Nat) := allocDemo (x+1)

def checkHdr (len : Nat) (ok : Bool) : Bool := len == 165 && ok
theorem checkHdr_weak : checkHdr 165 true = true := by simp [checkHdr]
theorem checkHdr_half (len : Nat) : checkHdr len false = false := by simp [checkHdr]
theorem forced (len : Nat) : checkHdr len false = false := by rw [checkHdr.eq_1]; simp
theorem checkHdr_full (len : Nat) (b : Bool) : checkHdr len b = (len == 165 && b) := by
  rw [checkHdr.eq_1]

def matched (x : Option (BitVec 8)) : BitVec 8 :=
  match x with
  | some a => if a < 2 then a + 1 else a ^^^ 8
  | none => 1
theorem matched_test : matched none = 1 := by simp [matched]

def decideOrder (x : UInt32) : Bool := decide (x ≤ 8)
def result (x : UInt64) : Except Nat UInt64 := .ok (x * 2)
def someResult (x : Int64) : Option Int64 := .some (x - 1)
def bits (x y : UInt8) := ((x &&& y) ||| (x ^^^ y)) <<< (x >>> y)
def branch (b : Bool) := dite (b = true) (fun _ => (1 : UInt16)) (fun _ => 2)
def choose (b : Bool) : Bool := cond b true false
def neq (n : Int) := !(n != 2) || n == 1

def compound (x : UInt64) := decide (x < 8 ∧ 0 ≤ x)
inductive Failure where
  | rejected
def noDefault (n : Nat) : Except Failure Nat := .ok n
def bytesSample := ∀ b : ByteArray, b.size = 0
def listSample := ∀ l : List Nat, l.length = 0
def arraySample := ∀ x : Array UInt8, x.size = 0
def uintSample := ∀ x : UInt64, x ≠ 18446744073709551615
def bitsSample := ∀ x : BitVec 16, x ≠ 65535
def intSample := ∀ x : Int64, x ≠ 165
def conditionalSample := ∀ x : Nat, x < 2 → x = 0
def trueSample := ∀ x : Nat, x = 0 → x < 2
def universalSample := ∀ x : Bool, x = false
def packetSample := ∀ p : Packet, (match p with | .ok .. => false | .err => true) = false

axiom P : Prop
axiom Q : Prop
axiom hPQ : P ∧ Q
theorem both : P ∧ Q := hPQ
theorem firstOnly : P := hPQ.1
def AliasP : Prop := P
theorem aliasOnly : AliasP := hPQ.1
def Inner (x : Nat) := x > 0
def Spec (x : Nat) := Inner x
theorem surface (x : Nat) (_ : Spec x) : True := trivial
theorem negative (x : Nat) (_ : ¬ Spec x) : True := trivial
def Flipped (p : Prop) := ¬ p
theorem higherSign (x : Nat) (_ : Flipped (Spec x)) : True := trivial
theorem invariant (x : Nat) : Spec x ↔ Spec x := Iff.rfl
end Semantic

namespace Constrained

structure Meta where
  owner : String
  balance : UInt64
  approved : Bool
  key : Nat

structure AccountView where
  metadata : Meta
  data : ByteArray

def transferChecks (a : AccountView) (dst : Nat) (amt : UInt64) : Bool :=
  a.data.get! 0 == 12 && a.metadata.key != dst && decide (amt ≤ a.metadata.balance)

def guarded (a : AccountView) (dst : Nat) (amt : UInt64) : Bool :=
  a.metadata.approved && transferChecks a dst amt

theorem denied (a : AccountView) (dst : Nat) (amt : UInt64)
    (_size : a.data.size = 170)
    (_tag : a.data[165]? = some 2 ∧ a.data[166]! = 7 ∧ a.data.get! 167 = 0 ∧
      a.data[168]! = 0 ∧ a.data[169]! = 0)
    (_owner : (a.metadata.owner == "program") = true)
    (_funds : 300 ≤ amt ∧ amt ≤ a.metadata.balance) (h : a.metadata.approved = false) :
    guarded a dst amt = false := by
  rw [guarded.eq_1, h]
  rfl

def credit (a : AccountView) (amt : UInt64) : AccountView :=
  {a with metadata := {a.metadata with balance := a.metadata.balance + amt}}

theorem credit_data (a : AccountView) (amt : UInt64) (_size : a.data.size = 170) :
    (credit a amt).data = a.data := by
  rw [credit.eq_1]

def inconsistent := ∀ a : AccountView, a.data.size = 170 → a.data.size = 165 →
  a.data[0]! = 12

def enabled (b : Bool) := b && true

theorem available : ∃ n : Nat, enabled (n == 3) = true := by
  refine ⟨3, ?_⟩
  rw [enabled.eq_1]
  rfl

def readPair (b : ByteArray) (i : Nat) : UInt16 :=
  b[i]!.toUInt16 ||| (b[i+1]!.toUInt16 <<< 8)

def word := ∀ b : ByteArray, (b.data.size == 207) = true → readPair b 165 = 513 →
  b.extract 170 173 = ⟨#[33, 34, 35]⟩ → b[166]! = 0

def collections := ∀ p : Array UInt8 × List String, 63 ≤ p.1.size → p.1[62]? = some 91 →
  p.2.take 2 = ["tag","body"] → p.2.length < 2

inductive Status where
  | rejected | waiting | accepted
  deriving DecidableEq

def limits := ∀ (x y : UInt32) (i : Int) (v : BitVec 16) (tag : Status) (n : Lean.Name),
  600 ≤ x → 400 ≤ y → x + y ≤ 1000 → i < -42 → 4000 < v → tag = .accepted →
  n = `payload → x ≠ 600

def alternative := ∀ (n : Nat) (b : Bool),
  (n < 2 ∧ n > 5) ∨ ((n == 777 || n == 778) = true ∧ b = true) →
    (if b then n < 700 else n = 0)

inductive Envelope where
  | pack (owner : String) (b : ByteArray)

def fromEnvelope (e : Envelope) := match e with
  | .pack owner b => owner == "alice" && b.size == 165 && b[164]! == 42

def singleCtor := ∀ e, fromEnvelope e = true → (match e with | .pack _ b => b[164]! = 0)

def readLong (b : ByteArray) (i : Nat) : UInt64 :=
  b[i]!.toUInt64 ||| (b[i+1]!.toUInt64 <<< 8) ||| (b[i+2]!.toUInt64 <<< 16) |||
  (b[i+3]!.toUInt64 <<< 24) ||| (b[i+4]!.toUInt64 <<< 32) ||| (b[i+5]!.toUInt64 <<< 40) |||
  (b[i+6]!.toUInt64 <<< 48) ||| (b[i+7]!.toUInt64 <<< 56)

def largeWord := ∀ b : ByteArray, b.size = 2048 → readLong b 2040 = 0x8877665544332211 →
  b[2047]! ≠ 136

def shared := ∀ (a b : UInt64) (x y : String), a = b → 8192 ≤ b → a < 8193 →
  x = "test" → y ≠ x → y = "test"

def cost (a : AccountView) : Nat :=
  if a.data[163]! == 99 then a.metadata.key + 1 else 0

theorem cost_spec (a : AccountView) (_size : a.data.size = 165) :
    cost a = (a.data[163]! == 99).toNat * (a.metadata.key + 1) := by
  rw [cost.eq_1]
  cases a.data[163]! == 99 <;> simp

end Constrained

/-! Statements that say less than they seem to, each beside a sound neighbour. -/
namespace Statements

def Collides (H : List Nat → Fin 7) : Prop := ∃ a b, a ≠ b ∧ H a = H b
def CollidesIn (H : List Nat → Fin 7) (qs : List (List Nat)) : Prop :=
  ∃ a ∈ qs, ∃ b ∈ qs, a ≠ b ∧ H a = H b
theorem anywhere (H : List Nat → Fin 7) (a b : List Nat) (h : H a = H b) : a = b ∨ Collides H :=
  if e : a = b then .inl e else .inr ⟨a, b, e, h⟩
theorem denied (H : List Nat → Fin 7) (free : ¬ Collides H) (a b : List Nat) (h : H a = H b) : a = b :=
  (anywhere H a b h).resolve_right free
structure Pair (H : List Nat → Fin 7) where
  a : List Nat
  b : List Nat
  ne : a ≠ b
  eq : H a = H b
theorem packaged (H : List Nat → Fin 7) (a b : List Nat) (h : H a = H b) : a = b ∨ Nonempty (Pair H) :=
  if e : a = b then .inl e else .inr ⟨⟨a, b, e, h⟩⟩
theorem located (H : List Nat → Fin 7) (a b : List Nat) (h : H a = H b) : a = b ∨ CollidesIn H [a, b] :=
  if e : a = b then .inl e else .inr ⟨a, by simp, b, by simp, e, h⟩

structure Block where
  lo : BitVec 64
  hi : BitVec 64
def Free (H : Block → BitVec 64) : Prop := ∀ x y, H x = H y → x = y
theorem shrinks (H : Block → BitVec 64) (h : Free H) (x y : Block) (e : H x = H y) : x.lo = y.lo := by
  rw [h x y e]
theorem widens (f : BitVec 64 → Block) (h : ∀ x y, f x = f y → x = y) (x y : BitVec 64)
    (e : f x = f y) : x.toNat = y.toNat := by rw [h x y e]

structure Cert where
  amount : Nat
  solvent : amount ≤ 100
def Solvent (c : Cert) : Prop := c.amount ≤ 100
theorem fieldAgain (c : Cert) : Solvent c := c.solvent
theorem weaker (c : Cert) : c.amount ≤ 200 := Nat.le_trans c.solvent (by decide)

def denoted (_ : List Nat) : Nat := 0
def forwarded (xs : List Nat) : Nat := denoted (xs.map (· + 1))
theorem agrees (xs : List Nat) : denoted xs = forwarded xs := rfl
theorem reverses (xs : List Nat) : xs.reverse.length = xs.length := List.length_reverse
def approve (_ : List Nat) : Bool := true
def Fine (n : Nat) : Prop := n = n

def swift (n : Nat) : Nat := n + 1
theorem reflexive (n : Nat) : swift n = swift n := rfl
@[implemented_by swift] def slow (n : Nat) : Nat := n + 1

end Statements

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

open AuditSeeds.Barriers in
private def checkBarriers : MetaM Unit := do
  let env ← getEnv
  let loop := "proof.opaque_while_in_spec"
  let opaqueRule := "proof.partial_or_extern_in_spec"
  let fs ← KernelBarriers.auditScope env #[
    ``viaPredicate, ``scanWhile_nonneg, ``scanBounded_nonneg, ``walkPartial_nonneg,
    ``readExternal_nonneg, ``withModel_eq, ``abstractOp_nonneg, ``io_refl, ``proofOnly, ``cliHelper]
  expect "statement barriers" fs [loop, opaqueRule, opaqueRule]
  for (rule, decl, kind, thm) in [
      (loop, ``scanWhile, "Lean.Loop.forIn", ``scanWhile_nonneg),
      (opaqueRule, ``walkPartial, "partial", ``walkPartial_nonneg),
      (opaqueRule, ``readExternal, "@[extern]", ``readExternal_nonneg)] do
    unless fs.any (fun f => f.decl == decl && f.severity == .P1 && f.rule == rule &&
        f.detail.contains kind && f.detail.contains (toString thm)) do
      throwError "missing barrier or wrong witness for {decl}\n{render fs}"
  unless ((← getConstInfo ``proofOnly).value! true).getUsedConstants.contains ``cliHelper do
    throwError "expected the proof to retain the helper"
  expect "no public statement" (← KernelBarriers.auditScope env #[``privateRoot, ``proofOnly]) []
  let r ← check .proofs ``viaPredicate [loop, opaqueRule]
  let path := s!"{``viaPredicate} → {``valid} → {privateToUserName ``pipeline}"
  unless r.findings.all (fun f => f.detail.contains s!"{path} → {f.decl}") do
    throwError "missing transitive witness\n{r.text}"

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

open CompiledSeed in
private def checkReplacements : MetaM Unit := do
  let env ← getEnv
  let scope : Scope := {modules := #[`LeanAudit.Fixtures.Compiled]}
  let r ← audit scope .compiled
  let missed := "compiled.csimp_missed_caller"
  let unwired := "compiled.unwired_fast_def"
  let dead := "ir.dead_field_alloc"
  -- The boxed adapters, both called siblings, a shared allocation, a
  -- conditional equation and the theorem on one sample must stay clean.
  expect "compiled module" r.findings [missed, unwired, dead, dead]
  for (rule, sev, n, evidence) in [
      (missed, Severity.P0, ``before, ["CompiledSeed.original", "CompiledSeed.replacement", toString env.mainModule]),
      (unwired, .P1, ``fastSum, ["CompiledSeed.slowSum_eq_fastSum", "CompiledSeed.caller calls CompiledSeed.slowSum"]),
      (dead, .P1, ``first, ["CompiledSeed.pack", "[0]", "#1"]),
      (dead, .P1, ``codeOnly, ["CompiledSeed.repack", "[0]", "#1"])] do
    unless r.findings.any (fun f => f.rule == rule && f.severity == sev && f.decl == n &&
        evidence.all (fun s => f.detail.contains s)) do
      throwError "missing {rule} witness: {r.text}"
  let narrow ← audit {scope with ns := ``fastSum} .compiled
  expect "count out-of-scope callers" narrow.findings [unwired]
  let normal ← audit {only := some ``before}
  expect "default" normal.findings [missed]
  let clean ← audit {only := some ``CompiledSeed.after} .compiled
  expect "compiled after rewrite" clean.findings []
  for n in #[``first, ``codeOnly] do
    let irOnly ← audit {only := some n} .fbip
    expect "IR only" irOnly.findings [dead]
  let rewrites := CSimpAudit.csimpMap env
  let ret := FnBody.ret (.var ⟨2⟩)
  let call := fun f => FnBody.vdecl ⟨2⟩ .object (.fap f #[.var ⟨1⟩]) ret
  let inspect := fun n b => CSimpAudit.missed rewrites n (CFG.build b)
  for suffix in [`_redArg, `_rarg, `_boxed, `_at_.example.spec_1._boxed] do
    let f := ``original ++ suffix
    expect "specialized target" (inspect `client (call f)) [missed]
    expect "partial application" (inspect `client (.vdecl ⟨2⟩ .object (.pap f #[]) ret)) [missed]
    expect "replacement fallback" (inspect (``replacement ++ suffix) (call f)) []
  expect "unreachable" (inspect `client (.jdecl ⟨3⟩ #[] (call ``original) ret)) []
  expect "lifted helper" (inspect `client (call (``original ++ `_redArg._lam_0))) []
  expect "specialization context" (inspect `client (call (`foo._at_ ++ ``original ++ `spec_0))) []
  let ds := #[``slowSum, ``fastSum, ``caller].filterMap fun n =>
    (IRFbip.find? env n).map fun d => (`Lib, d)
  let pair := fun ds table => CSimpAudit.unwired env table ds #[``CompiledSeed.pointFree] (fun _ => true)
  expect "point free" (pair ds rewrites) [unwired]
  expect "neither called" (pair (ds.filter (·.2.name != ``caller)) rewrites) []
  expect "registered reverse" (pair ds (rewrites.insert ``slowSum ``fastSum)) []
  let use := fun n => body n (call ``fastSum)
  expect "self checks" (pair (ds ++ #[ (`App, use `main), (`App.Tests, use `sample)]) rewrites) [unwired]
  expect "other production caller" (pair (ds.push (`App, use `entry)) rewrites) []

private def checkDeadFields : MetaM Unit := do
  let env ← getEnv
  let x : VarId := ⟨1⟩
  let y : VarId := ⟨2⟩
  let z : VarId := ⟨3⟩
  let ci : CtorInfo := ⟨`Prod.mk,0,2,0,0⟩
  let pair := fun a b => FnBody.vdecl ⟨4⟩ .object (.ctor ci #[.var a,.var b]) (.ret (.var ⟨4⟩))
  let j : JoinPointId := ⟨5⟩
  let jump := fun a => FnBody.jmp j #[.var a]
  let branch := fun a b => FnBody.case `Bool ⟨6⟩ .uint8 #[.ctor ⟨`Bool.true,1,0,0,0⟩ a, .default b]
  let step := FnBody.vdecl z .object (.fap `Nat.add #[.var y,.var x]) (jump z)
  let loop := fun exit => FnBody.jdecl j #[⟨y,false,.object⟩] (branch step exit) (jump x)
  let fields := fun b => CSimpAudit.computedFields env (CFG.build b)
  unless fields (loop (pair x y)) == #[1] && (fields (loop (pair y y))).isEmpty &&
      (fields (.jdecl j #[⟨y,false,.object⟩] (pair x y) (jump x))).isEmpty do
    throwError "loop-carried and shared fields confused"
  let k : JoinPointId := ⟨7⟩
  let joined := FnBody.jdecl k #[⟨⟨8⟩,false,.object⟩] (.ret (.var ⟨8⟩))
    (.vdecl y .object (.pap `worker #[.var x])
      (.vdecl z .object (.ctor ci #[.var x,.var y]) (.jmp k #[.var z])))
  unless fields joined == #[1] do throwError "lost constructor through jump"
  let stored := FnBody.vdecl y .object (.pap `worker #[.var x])
    (.set x 0 (.var y) (pair x y))
  unless (fields stored).isEmpty do throwError "stored closure reported as independent"
  let project := fun v i k => FnBody.vdecl z .object (.proj i v) k
  let release := fun v => FnBody.dec v 1 false false (.ret (.var z))
  let inspect := fun k =>
    let g := CFG.build (.vdecl x .object (.fap `produce #[]) k)
    CSimpAudit.deadFields env (({} : CSimpAudit.Roots).insert `client (g.loopInfo (fun _ => false)))
      fun n => if n == `produce then some (body n (loop (pair x y))) else none
  let via := fun k => FnBody.jdecl j #[⟨y,false,.object⟩] k (jump x)
  expect "forwarded aggregate" (inspect (via (project y 0 (release y)))) ["ir.dead_field_alloc"]
  for escape in [FnBody.ret (.var y), pair z y,
      .vdecl ⟨7⟩ .object (.fap `consume #[.var y]) (.ret (.var ⟨7⟩)),
      .vdecl ⟨7⟩ .object (.proj 1 y) (.ret (.var ⟨7⟩))] do
    expect "other use on one arm" (inspect (via (project y 0 (branch (release y) escape)))) []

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
    ⟨`a,`M,5,10,#[`a.b,`a.b.c],"refl",#[]⟩, ⟨`a.b,`M,7,10,#[`a.b.c],"refl",#[]⟩,
    ⟨`a.b.c,`M,11,10,#[],"decide",#[]⟩, ⟨`a.unused,`M,13,10,#[],"decide",#[]⟩]
  let clusters := KernelProfile.clusters samples
  unless clusters.size == 2 && clusters[0]!.rawHeartbeats == 24 && clusters[0]!.hottest == `a.unused &&
      clusters[1]!.rawHeartbeats == 12 do throwError "replay clustering failed"
  let groups := KernelProfile.groups samples
  unless groups.size == 2 && groups[0]!.rawHeartbeats == 23 && groups[0]!.nanos == 30 do
    throwError "nested proof group duplicated or merged by name alone"

open AuditSeeds.ScopeV5 in
private def checkScopeV5 : MetaM Unit := do
  let env ← getEnv
  let decls := #[
    ``WallCfg, ``wallCfg_active_ok, ``fake_sound, ``real_sound,
    ``vacuous_multi, ``witnessed_multi, ``witness_WitnessedPred,
    ``called_multi, ``caller_of_called
  ]
  let fs ← ProofHealth.auditScope env decls
  -- 1. spec.wallpaper: WallCfg.unused flagged (P1), WallCfg.active clean.
  unless fs.any (fun f => f.rule == "spec.wallpaper" && f.severity == .P1 && f.decl == ``WallCfg.unused) do
    throwError "missing spec.wallpaper on WallCfg.unused:\n{render fs}"
  if fs.any (fun f => f.rule == "spec.wallpaper" && f.decl == ``WallCfg.active) then
    throwError "false positive spec.wallpaper on WallCfg.active:\n{render fs}"
  -- 2. spec.closed_seed: fake_sound flagged (P2), real_sound clean.
  unless fs.any (fun f => f.rule == "spec.closed_seed" && f.severity == .P2 && f.decl == ``fake_sound) do
    throwError "missing spec.closed_seed on fake_sound:\n{render fs}"
  if fs.any (fun f => f.rule == "spec.closed_seed" && f.decl == ``real_sound) then
    throwError "false positive spec.closed_seed on real_sound:\n{render fs}"
  -- 3. spec.unwitnessed_premises: vacuous_multi flagged (P2), a name alone cannot witness a call.
  unless fs.any (fun f => f.rule == "spec.unwitnessed_premises" && f.severity == .P2 && f.decl == ``vacuous_multi) do
    throwError "missing spec.unwitnessed_premises on vacuous_multi:\n{render fs}"
  unless fs.any (fun f => f.rule == "spec.unwitnessed_premises" && f.decl == ``witnessed_multi) do
    throwError "a naming convention suppressed an unwitnessed premise"
  if fs.any (fun f => f.rule == "spec.unwitnessed_premises" && f.decl == ``called_multi) then
    throwError "false positive spec.unwitnessed_premises on clean control:\n{render fs}"

open AuditSeeds.Coverage in
private def checkSpecCoverage : MetaM Unit := do
  let r ← audit { ns := `AuditSeeds.Coverage } .proofs
  unless r.errors.isEmpty do throwError "coverage errors {r.errors}"
  let expected := [
    ("spec.uninhabited_class", Severity.P0, ``generic, "Unsupported"),
    ("spec.uninhabited_class", .P0, ``wrongType, "Supported Bool"),
    ("spec.record_hypothesis", .P1, ``assumes, "Pending"),
    ("spec.shape_only_coverage", .P1, ``emit, "2 theorem"),
    ("spec.shape_only_coverage", .P1, ``counted, "1 theorem"),
    ("spec.shape_only_coverage", .P1, ``maybeValue, "1 theorem"),
    ("spec.shape_only_coverage", .P1, ``tags, "1 theorem"),
    ("spec.missing_ctor_branch", .P2, ``dispatch, "2/4 constructors")]
  let fs := r.findings.filter fun f => expected.any (fun x => x.1 == f.rule)
  for (rule, severity, decl, detail) in expected do
    unless fs.any (fun f => f.rule == rule && f.severity == severity &&
        f.decl == decl && f.detail.contains detail) do
      throwError "missing {rule} on {decl} ({detail})\n{render fs}"
  for n in [``concrete, ``polymorphic, ``justified, ``packedLaw, ``plain, ``checked, ``mixed, ``universal] do
    if fs.any (·.decl == n) then throwError "unexpected coverage finding for {n}\n{render fs}"
  unless fs.size == expected.length do throwError "extra coverage findings\n{render fs}"
  let some branch := fs.find? (·.decl == ``dispatch) | throwError "missing dispatch"
  unless branch.detail.contains (toString ``Op.c) && branch.detail.contains (toString ``Op.d) do
    throwError "wrong missing constructors {branch.detail}"
  discard <| check .proofs ``wrongType ["spec.uninhabited_class", "spec.true_conclusion"]

open AuditSeeds.Statements in
private def checkStatements : MetaM Unit := do
  let r ← audit { ns := `AuditSeeds.Statements } .statements (opts := { jobs := 2 })
  unless r.errors.isEmpty do throwError "statement errors {r.errors}"
  let fs := r.findings.filter fun f => !["spec.shape_only_coverage", "spec.record_hypothesis"].contains f.rule
  let expected := [
    ("spec.unlocated_collision", ``anywhere), ("spec.unlocated_collision", ``denied),
    ("spec.unlocated_collision", ``packaged), ("spec.false_injectivity", ``shrinks),
    ("spec.restated_premise", ``fieldAgain), ("spec.ignored_input", ``agrees),
    ("spec.constant_checker", ``approve), ("spec.trivial_predicate", ``Fine),
    ("spec.true_conclusion", ``reflexive), ("trust.implemented_by", ``slow)]
  for (rule, n) in expected do
    unless fs.any fun f => f.rule == rule && f.decl == n do throwError "missing {rule} on {n}\n{render fs}"
  unless fs.size == expected.length do throwError "extra statement findings\n{render fs}"

open AuditSeeds.MutV5 in
private def checkMutateV5 : MetaM Unit := do
  let env ← getEnv
  let decls := #[
    ``weakCheck, ``weakCheck_only_a,
    ``strongCheck, ``strongCheck_sound,
    ``chargeCost, ``chargeCost_zero_fee,
    ``spendBudget, ``spendBudget_zero_cost,
    ``decStep, ``decStep_one
  ]
  let (rep, fs) ← Mutate.run env decls
  unless rep.totalMutants >= 7 && rep.killedByKernel >= 4 && rep.survived >= 3 do
    throwError "unexpected mutation counts: total={rep.totalMutants} killed={rep.killedByKernel} survived={rep.survived}\n{render fs}"
  -- Positive: weakCheck dropAndRight survives; chargeCost dropAddRight survives; spendBudget stagnateSub survives.
  unless rep.survivors.any (fun s => s.defName == ``weakCheck && s.mutantKind == .dropAndRight &&
      s.survivingTheorems == #[``weakCheck_only_a]) do
    throwError "missing weakCheck dropAndRight survivor:\n{rep.text}"
  unless rep.survivors.any (fun s => s.defName == ``chargeCost && s.mutantKind == .dropAddRight) do
    throwError "missing chargeCost dropAddRight survivor:\n{rep.text}"
  unless rep.survivors.any (fun s => s.defName == ``spendBudget && s.mutantKind == .stagnateSub) do
    throwError "missing spendBudget stagnateSub survivor:\n{rep.text}"
  -- Clean controls: strongCheck (both drops killed), weakCheck dropAndLeft (killed), decStep (killed).
  if rep.survivors.any (fun s => s.defName == ``strongCheck || s.defName == ``decStep ||
      (s.defName == ``weakCheck && s.mutantKind == .dropAndLeft)) then
    throwError "clean control survived mutation:\n{rep.text}"
  unless fs.all (fun f => f.severity == .P1 && f.rule == "mutate.survivor") do
    throwError "bad mutate finding shape:\n{render fs}"

open AuditSeeds.BisectV5 in
private def checkBisectV5 : MetaM Unit := do
  let env ← getEnv
  let some (.thmInfo dUnf) := env.find? ``bisect_unfolded | throwError "missing bisect_unfolded"
  let bUnf ← KernelProfile.bisectTheorem env dUnf
  unless bUnf.unfoldedDefs.contains ``heavyWrap do
    throwError "bisect missed unfolded heavyWrap: {bUnf.unfoldedDefs}"
  unless bUnf.culprits.any (fun c => c.decl == ``heavyWrap && c.bodySize > 0 && c.callDepth >= 1) do
    throwError "missing culprit metrics for heavyWrap"
  unless bUnf.culprits.any (fun c => c.decl == ``heavyStep && c.strictlyRequired &&
      c.hbOpaque > 0 && c.hbComparison > 0 && c.deltaHeartbeats == bUnf.rawHeartbeats - c.hbComparison) do
    throwError "no measured transitive probe: {toJson bUnf}"
  -- Clean control 1: parametric equality does not unfold unusedWrap.
  let some (.thmInfo dParam) := env.find? ``bisect_parametric | throwError "missing bisect_parametric"
  let bParam ← KernelProfile.bisectTheorem env dParam
  unless bParam.unfoldedDefs.isEmpty do
    throwError "parametric theorem falsely reported unfolded defs: {bParam.unfoldedDefs}"
  -- Clean control 2: theorem proved via a lemma referencing heavyWrap does not itself unfold heavyWrap.
  let some (.thmInfo dLem) := env.find? ``bisect_via_lemma | throwError "missing bisect_via_lemma"
  let bLem ← KernelProfile.bisectTheorem env dLem
  if bLem.unfoldedDefs.contains ``heavyWrap then
    throwError "lemma-mediated theorem falsely reported unfolding heavyWrap: {bLem.unfoldedDefs}"

open AuditSeeds.RuntimeFreeV5 in
private def checkRuntimeFreeV5 : MetaM Unit := do
  let x : VarId := ⟨1⟩
  let y : VarId := ⟨2⟩
  let ret := FnBody.ret (.var y)
  let mkDecl := fun b => Decl.fdecl `rfTest #[⟨x, false, .object⟩] .object b ⟨none, 3, 20⟩
  -- Positive: heap ctor, heap scalar box, pap, ap, non-persistent inc.
  let heapCtor := FnBody.vdecl y .object (.ctor ⟨`Prod.mk, 0, 2, 0, 0⟩ #[.var x, .var x]) ret
  expect "rf heap ctor" (IRFbip.inspectRuntimeFree (mkDecl heapCtor)) ["ir.heapBox"]
  let heapScalar := FnBody.vdecl y .object (.box .uint64 x) ret
  expect "rf heap scalar" (IRFbip.inspectRuntimeFree (mkDecl heapScalar)) ["ir.heapBox"]
  let papBody := FnBody.vdecl y .object (.pap `Nat.add #[.var x]) ret
  expect "rf pap" (IRFbip.inspectRuntimeFree (mkDecl papBody)) ["ir.closurePap"]
  let apBody := FnBody.vdecl y .object (.ap x #[.var x]) ret
  expect "rf ap" (IRFbip.inspectRuntimeFree (mkDecl apBody)) ["ir.closurePap"]
  let incBody := FnBody.inc x 1 false false (.ret (.var x))
  expect "rf inc" (IRFbip.inspectRuntimeFree (mkDecl incBody)) ["ir.rcInc"]
  -- Clean controls: unboxed enum tag ctor (0,0,0), persistent inc, and compiled scalarAdd.
  let tagCtor := FnBody.vdecl y .uint8 (.ctor ⟨`Bool.true, 1, 0, 0, 0⟩ #[]) ret
  expect "rf unboxed tag" (IRFbip.inspectRuntimeFree (mkDecl tagCtor)) []
  let persInc := FnBody.inc x 1 false true (.ret (.var x))
  expect "rf persistent inc" (IRFbip.inspectRuntimeFree (mkDecl persInc)) []
  let cleanScalar ← audit { only := some ``scalarAdd } .fbip {} { runtimeFree := true }
  expect "rf scalarAdd" cleanScalar.findings []
  let boxedPair ← audit { only := some ``pairBox } .fbip {} { runtimeFree := true }
  unless boxedPair.findings.any (fun f => f.severity == .P0 && f.rule == "ir.heapBox") do
    throwError "missing ir.heapBox on pairBox:\n{render boxedPair.findings}"

open AuditSeeds.RatchetV5 in
private def checkRatchetV5 : MetaM Unit := do
  let env ← getEnv
  let snap ← Ratchet.snapshot env #[] `AuditSeeds.RatchetV5
  unless snap.entries.size == 3 do
    throwError "expected 3 RatchetV5 entries, got {snap.entries.size}"
  -- JSON round-trip
  let some rtSnap := (fromJson? (toJson snap) : Except String Ratchet.Snapshot).toOption
    | throwError "Ratchet.Snapshot JSON round-trip failed"
  -- Clean control: comparing against itself yields 0 findings.
  let same := Ratchet.compare rtSnap rtSnap
  unless same.checkedTheorems == 3 && same.findings.isEmpty do
    throwError "self-ratchet produced findings:\n{same.text}"
  let some eOk := rtSnap.entries.find? (·.name == ``base_ok) | throwError "missing base_ok"
  let some eWeak := rtSnap.entries.find? (·.name == ``base_weakened) | throwError "missing base_weakened"
  let some eAx := rtSnap.entries.find? (·.name == ``base_extra_ax) | throwError "missing base_extra_ax"
  let base : Ratchet.Snapshot := { entries := #[eOk] }
  -- 1. Deleted theorem
  let delRep := Ratchet.compare base { entries := #[] }
  expect "ratchet deleted" delRep.findings ["ratchet.deleted"]
  -- 2. Type changed (added Prop premise)
  let weakAsOk : Ratchet.Entry := { eWeak with name := eOk.name }
  let chgRep := Ratchet.compare base { entries := #[weakAsOk] }
  expect "ratchet type_changed" chgRep.findings ["ratchet.type_changed"]
  unless chgRep.findings[0]!.detail.contains "added Prop premises" do
    throwError "missing added Prop premises detail: {chgRep.findings[0]!.detail}"
  -- 3. Axiom widened (Classical.choice entered cone)
  let axAsOk : Ratchet.Entry := { eAx with name := eOk.name }
  let axRep := Ratchet.compare base { entries := #[axAsOk] }
  expect "ratchet axiom_widened" axRep.findings ["ratchet.axiom_widened"]
  unless axRep.findings[0]!.detail.contains "Classical.choice" do
    throwError "missing Classical.choice detail: {axRep.findings[0]!.detail}"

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

open AuditSeeds.Semantic in
private def checkHealth : MetaM Unit := do
  let env ← getEnv
  let ns := (env.constants.map₂.toList.map Prod.fst).filter (`AuditSeeds.Semantic).isPrefixOf
  let fs ← ProofHealth.auditScope env ns.toArray
  let has := fun rule decl => fs.any fun f => f.rule == rule && f.decl == decl
  for (rule, positive, negative) in [
      ("spec.vacuous_cone", [``impossible], [``delayed_settlement,``mirror]),
      ("spec.domain_collapse", [``delayed_settlement,``mirror], [``spill,``nondegenerate,``explicitZero,``impossible]),
      ("spec.domain_collapse", [``Domains.arr,``Domains.list,``Domains.str,``Domains.bytes,``Domains.uni,``Domains.bits],
        [``Domains.empty,``Domains.emptyList,``Domains.emptyBytes,``Domains.emptyStr]),
      ("spec.wallpaper", [``Row.ignored,``Packet.ok ++ `field1,``Tag.tagged ++ `field0],
        [``Row.active,``Packet.ok ++ `field0,``Tag.tagged ++ `field1,``State.mem]),
      ("spec.trivial_witness", [``bogus_nv,``bogus_true], [``real_nv]),
      ("spec.unwitnessed_premises", [``forwarded,``forwarding], [``dormant])] do
    unless positive.all (has rule) && !negative.any (has rule) do
      throwError "bad {rule} set\n{render fs}"
  unless fs.any (fun f => f.decl == ``mirror && f.detail.contains "every byte") do
    throwError "expected a byte constraint, not an empty array"

open AuditSeeds.Semantic in
private def checkSemanticMutants : MetaM Unit := do
  let env ← getEnv
  for th in [``forced,``checkHdr_half,``checkHdr_weak,``checkHdr_full] do
    let (r,fs) ← Mutate.run env #[``checkHdr,th]
    unless r.totalMutants == 3 && r.totalMutants ==
        r.killedByKernel + r.killedBySemanticEval + r.survived + r.inconclusive do
      throwError "mutation accounting: {r.text}"
    if th == ``checkHdr_full then
      unless r.survived == 0 && r.killedByKernel == 0 && r.killedBySemanticEval == 3 do
        throwError "full statement should refute all mutants: {r.text}"
    else if th == ``checkHdr_weak then
      unless r.survived == 2 do throwError "ground-only coverage: {r.text}"
    else
      unless r.semanticSurvivors.any (·.mutantKind == .negateBool) &&
          fs.any (·.rule == "mutate.semantic_survivor") do throwError "guard coverage: {r.text}"
      if th == ``forced && (r.killedByKernel != 0 || r.killedBySemanticEval != 1) then
        throwError "old equation proof counted as a kill: {r.text}"
  let (r,_) ← Mutate.run env #[``matched,``matched_test]
  for k in [Mutate.MutantKind.flipOrder,.swapArithmetic,.dropLeft,.dropRight,.swapBranches,.takeThen,.takeElse] do
    unless r.survivors.any (·.mutantKind == k) do throwError "missing {k}: {r.text}"
  for (n,ops) in [(``decideOrder,[Mutate.MutantKind.flipOrder,.negateBool]),
      (``bits,[.dropLeft,.dropRight]),(``branch,[.swapBranches,.takeThen,.takeElse]),
      (``noDefault,[.dropResult]),(``result,[.dropResult,.dropRight]),(``someResult,[.dropResult,.swapArithmetic]),
      (``choose,[.flipLiteral,.swapBranches]),(``neq,[.dropOrLeft,.dropOrRight,.negateBool])] do
    let .defnInfo d ← getConstInfo n | throwError "missing {n}"
    let ms ← Mutate.generateMutants d.value 32
    let valid := ms.filter fun (_,v) =>
      let name := n ++ `testMut
      (env.toKernelEnv.addDeclCore 500000 0 (.defnDecl {d with name, value := v, all := [name]}) none).isOk
    for op in ops do
      unless valid.any (·.1 == op) do throwError "{n}: missing {op}, got {valid.map Prod.fst}"

  let c ← getConstInfo ``compound
  unless ((← Mutate.generateMutants c.value!).filter (·.1 == .flipOrder)).size == 2 do
    throwError "failed to find both order comparisons"
  for n in [``bytesSample,``listSample,``arraySample,``uintSample,``bitsSample,``intSample,
      ``conditionalSample,``universalSample,``packetSample,``trueSample] do
    let found ← Mutate.semanticRefute? (← getConstInfo n).value!
    if found.isSome == (n == ``trueSample) then throwError "incorrect semantic verdict on {n}"

open AuditSeeds.Constrained in
private def checkConstrained : MetaM Unit := do
  let env ← getEnv
  let (guards,_) ← Mutate.run env #[``guarded,``denied]
  unless guards.totalMutants == 2 && guards.killedByConstrainGen == 1 &&
      guards.killedBySemanticEval == 1 && guards.killedByKernel == 0 &&
      guards.survivors.any (·.mutantKind == .dropAndRight) &&
      guards.counterexamples.any (fun s => s.contains "dropAndLeft" &&
        s.contains "size=170" && s.contains "[0]=12" && s.contains "[166]=7") do
    throwError "guard inversion: {guards.text} {guards.counterexamples}"

  -- Changing the helper cannot affect a request denied by the outer guard.
  let (helpers,_) ← Mutate.run env #[``transferChecks,``denied]
  unless helpers.totalMutants > 0 && helpers.totalMutants == helpers.survived do
    throwError "short-circuited helper remained unresolved: {helpers.text}"

  let (credits,_) ← Mutate.run env #[``credit,``credit_data]
  unless credits.totalMutants == 3 && credits.survived == credits.totalMutants &&
      credits.survivors.any (fun s => s.mutantKind == .dropAddRight &&
        s.survivingTheorems == #[``credit_data]) do
    throwError "unobserved balance change: {credits.text}"

  let (sym,_) ← Mutate.run env #[``enabled,``available]
  unless sym.killedBySymbolic == 1 && sym.killedBySemanticEval == 1 &&
      sym.counterexamples.any (·.contains "flipLiteral") do
    throwError "expected a symbolic existential refutation: {sym.text}"

  -- The changed addition only runs on a rare tag. Neither the size premise
  -- nor the scalar equality in the postcondition gives that tag directly.
  let (r,_) ← Mutate.run env #[``cost,``cost_spec] {search := {maxBranches := 1}}
  unless r.killedByConstrainGen == 6 && r.counterexamples.any
      (fun s => s.contains "dropAddRight" && s.contains "[163]=99") do
    throwError "missed changed branch on the first row: {r.text}"

  for n in [``word,``collections,``limits,``alternative,``singleCtor,``largeWord,``shared,``inconsistent] do
    let found ← Mutate.semanticRefute? (← getConstInfo n).value!
    if found.isSome == (n == ``inconsistent) then throwError "incorrect constrained verdict on {n}"
    if n == ``singleCtor && !(found.getD "").contains "[164]=42" then
      throwError "single-constructor witness lost its tag"

private def checkTransitiveIR : MetaM Unit := do
  let report ← audit {only := some ``AuditSeeds.Semantic.rootDemo} .fbip
  unless report.findings.any (fun f => f.rule == "ir.heapBox" &&
      f.detail.contains "rootDemo → AuditSeeds.Semantic.allocDemo") do
    throwError "attribute lost its callee: {report.text}"
  let x : VarId := ⟨1⟩
  let ret := FnBody.ret (.var x)
  let call := fun f => FnBody.vdecl x .object (.fap f #[.var x])
  let root := body `root (call `helper ret)
  let mid := body `helper (call `alloc (call `root ret))
  let run := fun leaf => IRFbip.inspectRuntimeFree root fun n => #[mid,leaf].find? (·.name == n)
  expect "cycle" (run (body `alloc ret)) []
  for (rule,leaf) in [
      ("ir.heapBox",body `alloc (.vdecl x .object (.box .uint64 x) ret)),
      ("ir.closurePap",body `alloc (.vdecl x .object (.pap `fun1 #[]) ret)),
      ("ir.closurePap",body `alloc (.vdecl x .object (.ap x #[]) ret)),
      ("ir.rcInc",body `alloc (.inc x 1 false false ret)),
      ("ir.heapBox",Decl.extern `alloc #[] .object ⟨[.standard `all "lean_byte_array_push"]⟩)] do
    let fs := run leaf
    expect "transitive" fs [rule]
    unless fs[0]!.detail.contains "root → helper → alloc" do throwError "bad call path: {render fs}"

open AuditSeeds.Semantic in
private def checkPolarity : MetaM Unit := do
  let env ← getEnv
  let snap ← Ratchet.snapshot env #[] `AuditSeeds.Semantic
  let entry := fun n => (snap.entries.find? (·.name == n)).get!
  for (n,neg,pos) in [(``surface,true,false),(``negative,false,true),(``higherSign,false,true),(``invariant,true,true)] do
    let e := entry n
    unless e.negConeHashes.any (·.1 == ``Inner) == neg && e.posConeHashes.any (·.1 == ``Inner) == pos do
      throwError "wrong polarity {n}"
    let change := fun (xs : Ratchet.Cone) => xs.map fun (k,h) => (k, if k == ``Inner then "changed" else h)
    let c := {e with negConeHashes := change e.negConeHashes, posConeHashes := change e.posConeHashes}
    let r := Ratchet.compare { entries := #[e] } { entries := #[c] }
    expect "predicate drift" r.findings ((if neg then ["ratchet.premise_def_changed"] else []) ++
      (if pos then ["ratchet.post_def_changed"] else []))
  for (a,b,expected) in [(``firstOnly,``both,["ratchet.strengthened"]),(``both,``firstOnly,["ratchet.weakened"]),
      (``firstOnly,``aliasOnly,[])] do
    let r ← Ratchet.compareEnv {entries := #[entry a]} {entries := #[{entry b with name := a}]}
    expect "direction" r.findings expected
    if b == ``both && r.findings[0]!.severity != .INFO then throwError "strengthening failed gate"

set_option maxHeartbeats 2000000 in
run_meta do
  checkAlgo
  checkProofs
  checkBarriers
  checkCompiled
  checkIR
  checkReplacements
  checkDeadFields
  checkPaths
  checkCosts
  checkOwnership
  checkGraph
  checkKernel
  checkScopeV5
  checkSpecCoverage
  checkStatements
  checkMutateV5
  checkBisectV5
  checkRuntimeFreeV5
  checkRatchetV5
  checkTwins
  checkHealth
  checkSemanticMutants
  checkConstrained
  checkTransitiveIR
  checkPolarity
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
