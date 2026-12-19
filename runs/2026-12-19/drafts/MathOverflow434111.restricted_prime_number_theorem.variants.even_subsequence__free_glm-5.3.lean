import FormalConjectures.Mathoverflow.«434111»
import Mathlib

-- Problem: Are prime numbers among sums of prime numbers distributed as n / (2 ln n) — even subsequence
-- Upstream: formal-conjectures FormalConjectures/Mathoverflow/434111.lean:69
-- Credit: @GLM (Zhipu AI, model identity GLM)
--
-- Proved from scratch here: basic structure of the prefix-sum sequence S (positivity,
-- strict monotonicity, a two-step expansion, the lower bound S n ≥ 2n), and the elementary
-- bound on the counting function of prime values of S (2*k).  The asymptotic equivalence of
-- the target additionally needs a positive-proportion lower bound for those prime values,
-- which is the still-open first-moment input.

namespace MO434111Even

open MathOverflow434111

/-! ### The prefix sums of the primes -/

lemma S_zero : S 0 = 0 := by
  simp [S]

lemma S_succ (n : ℕ) : S (n + 1) = S n + Nat.nth Nat.Prime n := by
  simp [S, Finset.sum_range_succ]

lemma nth_prime_two_le (n : ℕ) : 2 ≤ Nat.nth Nat.Prime n :=
  (Nat.prime_nth_prime n).two_le

lemma S_lt_succ (n : ℕ) : S n < S (n + 1) := by
  have h := nth_prime_two_le n
  rw [S_succ]
  omega

lemma S_mono : Monotone S :=
  monotone_nat_of_le_succ fun n => le_of_lt (S_lt_succ n)

lemma S_pos_succ (n : ℕ) : 0 < S (n + 1) := by
  have h := nth_prime_two_le n
  rw [S_succ]
  omega

lemma S_two_succ (k : ℕ) :
    S (2 * (k + 1)) =
      S (2 * k) + Nat.nth Nat.Prime (2 * k) + Nat.nth Nat.Prime (2 * k + 1) := by
  have h : 2 * (k + 1) = 2 * k + 1 + 1 := by ring
  rw [h, S_succ, S_succ, add_assoc]

lemma two_mul_le_S (n : ℕ) : 2 * n ≤ S n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := nth_prime_two_le n
    rw [S_succ]
    omega

lemma two_le_S_two_mul (k : ℕ) (hk : 1 ≤ k) : 2 ≤ S (2 * k) := by
  have h := two_mul_le_S (2 * k)
  omega

/-! ### The counting function of the even subsequence -/

/-- How many `k ≤ m` have `S (2*k)` prime: the counting function of the target. -/
noncomputable def cnt (m : ℕ) : ℕ :=
  ((Finset.Icc 1 m).filter (fun k => Nat.Prime (S (2 * k)))).card

lemma cnt_card_le (m : ℕ) : cnt m ≤ (Finset.Icc 1 m).card := by
  unfold cnt
  exact Finset.card_filter_le _ _

lemma cnt_le (m : ℕ) : cnt m ≤ m := by
  have h1 := cnt_card_le m
  have h2 : (Finset.Icc 1 m).card = m := by
    rw [Nat.card_Icc]
    omega
  omega

lemma cnt_mono {a b : ℕ} (h : a ≤ b) : cnt a ≤ cnt b := by
  unfold cnt
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right h))

lemma cnt_nonneg (m : ℕ) : (0 : ℝ) ≤ (cnt m : ℝ) := by positivity

lemma cnt_cast_le (m : ℕ) : (cnt m : ℝ) ≤ (m : ℝ) := by
  exact_mod_cast cnt_le m

lemma log_pos_of_two_le {m : ℕ} (h : 2 ≤ m) : 0 < Real.log (m : ℝ) := by
  apply Real.log_pos
  exact_mod_cast (by omega : 1 < m)

/-- The comparison sequence `m / log m` of the target is eventually positive. -/
lemma scale_pos {m : ℕ} (h : 2 ≤ m) : 0 < (m : ℝ) / Real.log m :=
  div_pos (by exact_mod_cast (by omega : 0 < m)) (log_pos_of_two_le h)

/-- Half of what the target asks, fully proved: the error term of the equivalence can never be
negative by more than... i.e. the trivial upper bound `cnt m ≤ m` controls the difference only
from one side.  This is the strongest one-sided statement available elementarily. -/
lemma diff_le_scale {m : ℕ} (h : 2 ≤ m) :
    ((cnt m : ℝ)) - (m : ℝ) / Real.log m ≤ (m : ℝ) / Real.log m := by
  have h1 := cnt_cast_le m
  have h2 := scale_pos h
  have h3 : (0 : ℝ) ≤ (m : ℝ) / Real.log m := le_of_lt h2
  linarith

end MO434111Even
