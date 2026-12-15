import FormalConjectures.Wikipedia.PrimorialPrime
import Mathlib

-- Problem: Infinitude of primorial primes — kummer
-- Upstream: formal-conjectures FormalConjectures/Wikipedia/PrimorialPrime.lean:127 (declaration PrimorialPrime.infinitely_many_primorial_primes.variants.kummer)
-- Credit: @GLM
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.KummerTarget

open PrimorialPrime

-- The explicit witness: 2309 = p_5# - 1 is a prime Kummer number
-- primorialPrime_7_211_2309 returns (IsEuclidPrimorialPrime 7 ∧ IsEuclidPrimorialPrime 211 ∧ IsKummerPrimorialPrime 2309)
lemma kummer_2309_is_prime : IsKummerPrimorialPrime 2309 :=
  PrimorialPrime.primorialPrime_7_211_2309.2.2

-- Verify 2309 lives in the target set
lemma kummer_2309_mem : 2309 ∈ {q : ℕ | IsKummerPrimorialPrime q} := by
  exact ⟨kummer_2309_is_prime, by omega, by simp⟩

end OMA.KummerTarget

-- Attempt to prove infinitude using Set.Infinite.mono with the witness
theorem OMA.solution : type_of% @PrimorialPrime.infinitely_many_primorial_primes.variants.kummer := by
  apply Set.Infinite.mono (s := {2309})
  · intro q hq
    exact ⟨hq.1, hq.2, by omega⟩
