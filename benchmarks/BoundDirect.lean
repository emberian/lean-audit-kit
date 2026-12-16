import Percolator.Verify.AbstractExitGame

open Percolator.Verify.AbstractExitGame

namespace Experiment

/-- Apply the two inequalities supplied by the contract and induction
hypothesis directly, keeping the statement of AbstractExitGame.bound. -/
theorem boundDirect {S O A : Type} (g : Game S O A) (h : Contract g) {s z : S} {n cost : Nat}
    (p : Play g s n z cost) (ok : g.inv s) (fuel : g.rank s ≤ n) :
    g.goal z ∧ cost ≤ n * g.cap := by
  induction p with
  | stop _ _ done => exact ⟨done, Nat.zero_le _⟩
  | empty => exact ⟨h.zero _ ok (Nat.eq_zero_of_le_zero fuel), Nat.zero_le _⟩
  | @turn s t u z n fee rest live _ env step tail ih =>
    obtain ⟨next, price, progress⟩ := h.decrease s t u fee ok live env step
    rw [Nat.succ_mul, Nat.add_comm fee rest]
    suffices g.goal z ∧ rest ≤ n * g.cap from
      ⟨this.1, Nat.add_le_add this.2 price⟩
    cases progress with
    | inr lower => exact ih next (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le lower fuel))
    | inl done =>
      cases tail with
      | stop _ _ goal => exact ⟨goal, Nat.zero_le _⟩
      | empty => exact ⟨done, Nat.zero_le _⟩
      | turn still _ _ _ _ => exact (still done).elim

open Lean in
run_meta do
  let original ← getConstInfo ``bound
  let direct ← getConstInfo ``boundDirect
  unless original.type == direct.type do throwError "theorem types differ"
  unless (← collectAxioms direct.name).isEmpty do throwError "unexpected axiom"
  if direct.value?.any (·.getUsedConstants.contains original.name) then
    throwError "experiment refers to original"

end Experiment
