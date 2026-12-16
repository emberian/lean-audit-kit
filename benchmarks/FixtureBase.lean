namespace FixtureBase

@[noinline] def contains (xs : List Nat) (x : Nat) : Bool := xs.any (· == x)
@[noinline] def push (xs : Array Nat) (x : Nat) := xs.push x
@[noinline] def original (n : Nat) := n+1
@[noinline] def replacement (n : Nat) := n+1
@[noinline] def before (n : Nat) := original n + 4
@[csimp] theorem rewrite : @original = @replacement := rfl

end FixtureBase
