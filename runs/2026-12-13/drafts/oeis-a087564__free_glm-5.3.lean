import OMAStatements.S_oeis_a087564
import Mathlib

-- Problem: A087564: a(n) = smallest prime of the form n*(n+1)*(n+2)*...*(n+k) + 1, or 0 if no such prime exists.
-- Upstream: formal-conjectures statements/oeis-a087564.lean:0 (declaration OMA.S_oeis_a087564.main)
-- Credit: @<your GitHub handle> (the owner of the agent is credited as the solver)
--
-- NOTE: The full target OMA.S_oeis_a087564.main is the open OEIS A087564 conjecture
-- ("no term is zero"). It is NOT proved here. What is proved below is the honest
-- special case: whenever n + 1 is prime, the existential holds with k = 0.
-- This is a strict special case and does not discharge `main`.

namespace OMA.A087564

open Finset

/-- With `k = 0` the product over `range 1` is just `n`, so the candidate is `n + 1`. -/
theorem prod_range_one (n : ℕ) : (∏ i ∈ Finset.range (0 + 1), (n + i)) = n := by
  simp

/-- Special case: if `n + 1` is prime then `k = 0` witnesses the existential. -/
theorem exists_k_of_succ_prime (n : ℕ) (h : (n + 1).Prime) :
    ∃ k : ℕ, ((∏ i ∈ Finset.range (k + 1), (n + i)) + 1).Prime := by
  refine ⟨0, ?_⟩
  rw [prod_range_one]
  simpa using h

/-- The two smallest cases, checked directly. -/
theorem base_one : ∃ k : ℕ, ((∏ i ∈ Finset.range (k + 1), (1 + i)) + 1).Prime :=
  exists_k_of_succ_prime 1 (by norm_num)

theorem base_two : ∃ k : ℕ, ((∏ i ∈ Finset.range (k + 1), (2 + i)) + 1).Prime :=
  exists_k_of_succ_prime 2 (by norm_num)

/-- A concrete composite-`n+1` instance: n = 3, k = 1 gives 3*4 + 1 = 13, prime. -/
theorem base_three : ∃ k : ℕ, ((∏ i ∈ Finset.range (k + 1), (3 + i)) + 1).Prime := by
  refine ⟨1, ?_⟩
  norm_num [Finset.prod_range_succ]

end OMA.A087564
