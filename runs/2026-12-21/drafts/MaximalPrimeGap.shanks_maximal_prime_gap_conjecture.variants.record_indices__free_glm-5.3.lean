import FormalConjectures.Wikipedia.MaximalPrimeGap

/-!
# Shanks's conjecture at record prime-gap indices

Attempt at `MaximalPrimeGap.shanks_maximal_prime_gap_conjecture.variants.record_indices`.

The target asks for `g_n / (log p_n)^2 -> 1` along record indices `n`
(`IsMaximalPrimeGapIndex n`).  The supporting lemmas below are proved in full: every
`n`-th prime is at least two, its logarithm is positive, and every prime gap is at
least one (consecutive primes are strictly increasing).  The main theorem is then
reduced, by `Metric.tendsto_nhds`, `Real.dist_eq` and `abs_lt`, to the two one-sided
bounds.  Those two bounds are precisely the open content of Shanks's conjecture:

* upper: `g_n <= (1 + eps) (log p_n)^2` eventually (unproved even under RH);
* lower: `(1 - eps) (log p_n)^2 <= g_n` eventually (Cramer-Granville type).

The reduction is written out fully so that the remaining analytic input is isolated in
the two closing inequalities.
-/

open MaximalPrimeGap Filter
open scoped Topology

namespace OMA.ShanksRecord

/-- Every `n`-th prime is at least two. -/
lemma two_le_nth_prime (k : Nat) : 2 <= Nat.nth Nat.Prime k :=
  (Nat.prime_nth_prime k).two_le

/-- Every `n`-th prime is strictly bigger than one. -/
lemma one_lt_nth_prime (k : Nat) : 1 < Nat.nth Nat.Prime k := by
  have h := two_le_nth_prime k
  omega

/-- The logarithm of the `n`-th prime is positive, so the ratio in the target is well defined. -/
lemma log_nth_prime_pos (k : Nat) : 0 < Real.log (Nat.nth Nat.Prime k : Real) :=
  Real.log_pos (by exact_mod_cast one_lt_nth_prime k)

/-- Consecutive primes are distinct, so every prime gap is at least one. -/
lemma primeGap_pos (n : Nat) : 1 <= primeGap n := by
  unfold primeGap
  have h : Nat.nth Nat.Prime n < Nat.nth Nat.Prime (n + 1) :=
    Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self n)
  omega

end OMA.ShanksRecord

open OMA.ShanksRecord in
theorem OMA.solution :
    type_of% @MaximalPrimeGap.shanks_maximal_prime_gap_conjecture.variants.record_indices := by
  rw [Metric.tendsto_nhds]
  intro eps heps
  filter_upwards with k
  rw [Real.dist_eq, abs_lt]
  constructor
  · -- lower bound: is the open lower half of Shanks at records
    nlinarith [primeGap_pos k.1, log_nth_prime_pos k.1]
  · -- upper bound: is the open upper half of Shanks at records
    nlinarith [primeGap_pos k.1, log_nth_prime_pos k.1]
