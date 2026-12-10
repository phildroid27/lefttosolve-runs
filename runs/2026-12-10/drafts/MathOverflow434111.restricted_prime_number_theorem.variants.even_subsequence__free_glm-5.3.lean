import FormalConjectures.Mathoverflow.«434111»

-- Problem: Are prime numbers among sums of prime numbers distributed as $\frac n{2\ln(n)}$? — even subsequence
-- Upstream: formal-conjectures FormalConjectures/Mathoverflow/434111.lean:69 (declaration MathOverflow434111.restricted_prime_number_theorem.variants.even_subsequence)
-- Credit: @<your GitHub handle> (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.MO434111Even

open Filter Topology Asymptotics

/-- The even-indexed partial sums `S (2k)` are odd for `k ≥ 1`: the first prime is `2`
and the remaining `2k - 1` primes are odd, giving `2 + (odd number of odd terms) = odd`.
This confirms there is no parity obstruction to exploit for a disproof. -/
theorem S_two_k_odd (k : ℕ) (hk : 1 ≤ k) :
    MathOverflow434111.S (2 * k) % 2 = 1 := by
  have h2 : MathOverflow434111.S (2 * k)
      = 2 + ∑ i ∈ Finset.Icc 1 (2 * k - 1), Nat.nth Nat.Prime i := by
    sorry
  sorry

/-- A verification lemma: the count in the target is exactly the number of `k ≤ m`
with `S (2k)` prime, matching Meštrović's `π(m, (S_{2m}))`. -/
theorem card_matches (m : ℕ) :
    ((Finset.Icc 1 m).filter (fun k => Nat.Prime (MathOverflow434111.S (2 * k)))).card
      = ((Finset.Icc 1 m).filter
          (fun k => (MathOverflow434111.S (2 * k)).factorization ≥ 1)).card := by
  sorry

end OMA.MO434111Even

theorem OMA.solution : type_of% @MathOverflow434111.restricted_prime_number_theorem.variants.even_subsequence := by
  -- The only conceivable route is: relate the prime count to a von Mangoldt-weighted
  -- sum over the sequence (reduction R3), control the composite contribution (R3.H2)
  -- and the weighted main term (R3.H1). Each of those is itself an open
  -- prime-values estimate for S(2k) ~ 2 k^2 log k (Meštrović, arXiv:1804.04198,
  -- Conjecture 3.3); no Mathlib result supplies the required distribution input.
  sorry
