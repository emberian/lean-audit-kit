import FixtureBase

namespace Fixture

def after (n : Nat) := FixtureBase.original n + 5
def keep (xs : Array Nat) (x : Nat) := (FixtureBase.push xs x, xs)
def consume (xs : Array Nat) (x : Nat) := FixtureBase.push xs x
def lookup (xs : List Nat) : Nat → Bool
  | 0 => false
  | n+1 => if FixtureBase.contains xs n then true else lookup xs n

axiom fake : True
theorem usesFake : True := fake

end Fixture
