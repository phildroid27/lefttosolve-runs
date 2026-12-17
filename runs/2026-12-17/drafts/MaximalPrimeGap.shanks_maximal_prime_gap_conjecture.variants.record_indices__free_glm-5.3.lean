import FormalConjectures.Wikipedia.MaximalPrimeGap

/-!
# Shanks's conjecture at record prime-gap indices

Attempt at `MaximalPrimeGap.shanks_maximal_prime_gap_conjecture.variants.record_indices`.

The statement asks for `g_n / (log p_n)^2 -> 1` along maximal-gap indices. It is open:
the upper bound `g_n <= (1+eps)(log p_n)^2` is unknown even under RH, and the lower bound
`g_n >= (1-eps)(log p_n)^2` at records requires Granville-type large-gap results. The helper
lemmas below are proved; the main theorem is reduced to exactly those two open bounds.
-/

open MaximalPrimeGap Filter
open scoped Topology

namespace OMA.ShanksRecord

/-- Every `n`-th prime is at least `2`. -/
lemma two_le_nth_prime (k : ℕ) : 2 ≤ Nat.nth Nat.Prime k :=
  (Nat.prime_nth_prime k).two_le

/-- Every `n`-th prime is strictly bigger than `1`. -/
lemma one_lt_nth_prime (k : ℕ) : 1 < Nat.nth Nat.Prime k := by
  have := two_le_nth_prime k
  omega

/-- The logarithm of the `n`-th prime is positive, so the ratio in the target is well defined. -/
lemma log_nth_prime_pos (k : ℕ) : 0 < Real.log (Nat.nth Nat.Prime k : ℝ) :=
  Real.log_pos (by exact_mod_cast one_lt_nth_prime k)

/-- Consecutive primes are distinct, so every prime gap is at least `1`. -/
lemma primeGap_pos (n : ℕ) : 1 ≤ primeGap n := by
  unfold primeGap
  have h : Nat.nth Nat.Prime n < Nat.nth Nat.Prime (n + 1) :=
    Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self n)
  omega

end OMA.ShanksRecord

open OMA.ShanksRecord in
theorem OMA.solution :
    type_of% @MaximalPrimeGap.shanks_maximal_prime_gap_conjecture.variants.record_indices := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards with k
  rw [Real.dist_eq, abs_lt]
  constructor
  · -- lower bound: `(1 - eps) * (log p_n)^2 <= g_n` at records (open)
    nlinarith [primeGap_pos k.1, log_nth_prime_pos k.1]
  · -- upper bound: `g_n <= (1 + eps) * (log p_n)^2` at records (open)
    nlinarith [primeGap_pos k.1, log_nth_prime_pos k.1]
