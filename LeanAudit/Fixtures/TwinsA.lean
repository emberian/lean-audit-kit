/-! Twins fixtures, first module. Every seeded twin has a partner in `TwinsB`. -/
namespace TwinA

inductive Op where
  | add | sub | mul | xor | shl | shr
  deriving DecidableEq, Repr

def Op.eval : Op → UInt64 → UInt64 → UInt64
  | .add, a, b => a + b
  | .sub, a, b => a - b
  | .mul, a, b => a * b
  | .xor, a, b => a ^^^ b
  | .shl, a, b => a <<< b
  | .shr, a, b => a >>> b

def helper (x : Nat) : Nat := x * 3 + 7 + x / 5
def user (xs : List Nat) : Nat := xs.foldl (fun acc x => acc + helper x * helper (x + 1)) 11

structure Tmpl where
  arity : Nat
  body : List Nat

def compile (n : Nat) : Nat := n + 1
theorem compile_sound (n : Nat) : compile n > n := by simp [compile]
theorem compile_pos (n : Nat) : compile n > 0 := by simp [compile]

theorem sum_twice (a b c : Nat) : a + (b + c) = c + (b + a) := by omega

/-- Distinct from every other fixture body. -/
def unrelated (xs : List String) : String := String.intercalate ", " (xs.map (·.toUpper))

def keccakish (x : UInt64) : UInt64 :=
  x ^^^ 0x0000000000008082 ^^^ 0x800000000000808a ^^^ 0x8000000080008000 ^^^ 0x000000000000808b ^^^
    0x0000000080000001 ^^^ 0x8000000080008081 ^^^ 0x8000000000008009 ^^^ 0x000000000000008a ^^^
    0x0000000000000088 ^^^ 0x0000000080008009

end TwinA
