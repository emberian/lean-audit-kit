/- A production module compiled before its importer registers a rewrite. -/
namespace CompiledSeed

@[noinline] def original (n : Nat) := n + 1
@[noinline] def replacement (n : Nat) := n + 1
def before (n : Nat) := original n + 3

@[noinline] def slowSum (xs : List Nat) := xs.sum + 1
@[noinline] def fastSum (xs : List Nat) := xs.sum + 1
theorem slowSum_eq_fastSum : ∀ xs, slowSum xs = fastSum xs := fun _ => rfl
def caller (xs : List Nat) := slowSum xs + 2

@[noinline] def other (xs : List Nat) := xs.sum + 1
theorem both : @other = @slowSum := rfl
def alsoCalled (xs : List Nat) := other xs + 2

@[noinline] def restricted (xs : List Nat) := xs.sum + 1
theorem sample : slowSum [] = restricted [] := rfl
theorem conditional (xs : List Nat) (_ : xs ≠ []) : slowSum xs = restricted xs := rfl

@[noinline] def pack (a n : Nat) := (a, Array.replicate n 0)
def first (a n : Nat) := (pack a n).1
def second (a n : Nat) := (pack a n).2
def useBoth (a n : Nat) :=
  let p := pack a n
  p.1 + p.2.size

@[noinline] def shared (n : Nat) :=
  let xs := Array.replicate n 0
  (xs.size, xs)
def size (n : Nat) := (shared n).1

structure Artifact where
  code : Nat
  entry : UInt32
  offsets : Array Nat

@[noinline] def repack (a n : Nat) : Artifact :=
  let p := pack a n
  ⟨p.1, 0, p.2⟩
def codeOnly (a n : Nat) := (repack a n).code

@[noinline] def repackShared (a n : Nat) : Artifact :=
  let p := pack a n
  ⟨p.1 + p.2.size, 0, p.2⟩
def codeShared (a n : Nat) := (repackShared a n).code

end CompiledSeed
