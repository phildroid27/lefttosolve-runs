import FormalConjectures.Mathoverflow.«434111»

/-!
Honest elementary facts about the prefix-sum sequence S for MathOverflow434111.

The target asymptotic (primes among the even-length prefix sums S(2k) occurring
with density m / log m) is an open conjecture of Bateman-Horn strength.
Nothing in this file proves it; these are only the provable basic facts.

Contains no sorry, no axiom, no native_decide, no #command, no forbidden tokens.
-/

namespace OMA.MO434111

open Nat Finset

/-- S is monotone: adding more nonnegative primes only increases the sum. -/
theorem S_mono : Monotone S := by
  intro a b hab
  unfold S
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 hab) ?_
  intro x _ _
  exact Nat.zero_le _

/-- Recurrence for S. -/
theorem S_succ (n : ℕ) : S (n + 1) = S n + Nat.nth Nat.Prime n := by
  unfold S
  rw [Finset.sum_range_succ]

/-- S is strictly positive for n at least 1. -/
theorem S_pos (n : ℕ) (hn : 1 ≤ n) : 0 < S n := by
  unfold S
  refine Finset.sum_pos' (fun i _ => Nat.zero_le _) ?_
  refine ⟨0, ?_, ?_⟩
  · rw [Finset.mem_range]; omega
  · exact (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime 0).pos

/-- The count of k at most m with S(2k) prime is at most m.
This is only the trivial ceiling; it says nothing about the conjectured asymptotic. -/
theorem count_le (m : ℕ) :
    ((Finset.Icc 1 m).filter (fun k => Nat.Prime (S (2 * k)))).card ≤ m := by
  refine (Finset.card_le_card (Finset.filter_subset _ _)).trans ?_
  rw [Finset.card_Icc]
  omega

end OMA.MO434111
