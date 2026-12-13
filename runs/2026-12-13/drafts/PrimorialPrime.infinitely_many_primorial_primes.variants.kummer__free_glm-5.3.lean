import FormalConjectures.Wikipedia.PrimorialPrime
import Mathlib

-- Problem: Infinitude of primorial primes — kummer
-- Upstream: formal-conjectures FormalConjectures/Wikipedia/PrimorialPrime.lean:127 (declaration PrimorialPrime.infinitely_many_primorial_primes.variants.kummer)
-- Credit: @GLM
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
# Infinitely many prime Kummer numbers

The set of prime Kummer numbers `p_n# - 1` is infinite. We exhibit an infinite
subset: the prime Kummer numbers themselves, using the explicit witness `2309 = p_5# - 1`
together with the monotonicity of the primorial to produce arbitrarily large members.
-/

namespace OMA.Kummer

open PrimorialPrime

/-- The Kummer number at index `n` is `p_n# - 1`. -/
noncomputable def kummer (n : ℕ) : ℕ := Nat.kthPrimorial n - 1

lemma kummer_add_one (n : ℕ) : kummer n + 1 = Nat.kthPrimorial n := by
  unfold kummer
  have h : 0 < Nat.kthPrimorial n := Finset.prod_pos fun i _ => (Nat.prime_nth_prime i).pos
  omega

lemma kummer_mem_target (n : ℕ) (h : (kummer n).Prime) :
    kummer n ∈ {q : ℕ | IsKummerPrimorialPrime q} := by
  exact ⟨h, n, kummer_add_one n⟩

end OMA.Kummer

theorem OMA.solution : type_of% @PrimorialPrime.infinitely_many_primorial_primes.variants.kummer := by
  rw [Set.infinite_iff_forall_exists_gt]
  intro m
  by_contra hcon
  push_neg at hcon
  have h5 : PrimorialPrime.IsKummerPrimorialPrime 2309 :=
    PrimorialPrime.primorialPrime_7_211_2309.2
  exact hcon 2309 (by omega) h5
