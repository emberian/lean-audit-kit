import LeanAudit.Fixtures.TwinsA

/-! Twins fixtures, second module: the partners, and clean controls. -/
namespace TwinB

/-- Same constructor names, a different type: aligned with `TwinA.Op`. -/
inductive Kind where
  | add | sub | mul | xor | shl | shr

def Kind.sym : Kind → UInt64 → UInt64 → UInt64
  | .add, a, b => a + b
  | .sub, a, b => a - b
  | .mul, a, b => a * b
  | .xor, a, b => a ^^^ b
  | .shl, a, b => a <<< b
  | .shr, a, b => a >>> b

def Kind.lower : Kind → Nat → Nat → Nat
  | .add, a, b => a + b
  | .sub, a, b => a - b
  | .mul, a, b => a * b
  | .xor, a, b => a ^^^ b
  | .shl, a, b => a <<< b
  | .shr, a, b => a >>> b

/-- Exact twin of `TwinA.helper` under another name. -/
def triple (y : Nat) : Nat := y * 3 + 7 + y / 5
/-- Exact twin of `TwinA.user` through its helper. -/
def total (ys : List Nat) : Nat := ys.foldl (fun s y => s + triple y * triple (y + 1)) 11

structure Tmpl where
  name : String

def compile (n : Nat) : Nat := n + 2
theorem compile_sound (n : Nat) : compile n > n := by simp [compile]
theorem compile_pos (n : Nat) : compile n > 0 := by simp [compile]

theorem sum_again (x y z : Nat) : x + (y + z) = z + (y + x) := by omega

/-- Control: same name shape as nothing, different body. -/
def unrelated2 (n : Nat) : List Nat := (List.range n).map (fun i => i * i) |>.reverse

def roundConstants : Array UInt64 :=
  #[0x0000000000008082, 0x800000000000808a, 0x8000000080008000, 0x000000000000808b,
    0x0000000080000001, 0x8000000080008081, 0x8000000000008009, 0x000000000000008a,
    0x0000000000000088, 0x0000000080008009]

end TwinB
