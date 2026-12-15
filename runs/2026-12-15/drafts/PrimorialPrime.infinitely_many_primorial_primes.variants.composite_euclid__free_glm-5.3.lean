import FormalConjectures.Wikipedia.PrimorialPrime
import Mathlib

-- Problem: Infinitude of primorial primes — composite euclid
-- Upstream: formal-conjectures FormalConjectures/Wikipedia/PrimorialPrime.lean:141 (declaration PrimorialPrime.infinitely_many_primorial_primes.variants.composite_euclid)
-- Credit: @GLM
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
--
-- The target is the standing open problem "are infinitely many Euclid numbers p_n# + 1 composite".
-- This file proves the honest reduction step R1.H2 (a proper divisor forces compositeness) and
-- the structural facts about Euclid numbers that any attack needs. The open core is the
-- infinitude of indices n admitting a prime p with p^2 <= p_n# + 1 and p_n# = p - 1 (mod p).

namespace OMA.EuclidCompositeTarget

open PrimorialPrime

/-- A proper divisor `1 < d < m` of `m` makes `m` composite. -/
lemma composite_of_dvd {m d : ℕ} (hd1 : 1 < d) (hdm : d < m) (hdvd : d ∣ m) :
    m.Composite := by
  refine ⟨by omega, ?_⟩
  intro hp
  have hdm' : d = m := (hp.eq_one_or_self_of_dvd d hdvd).resolve_left (by omega)
  omega

/-- Every Euclid number is at least `2`. -/
lemma euclid_gt_one (n : ℕ) : 1 < EuclidNumbers.Euclid n := by
  rw [PrimorialPrime.euclid_eq_kthPrimorial_add_one]
  have hpos : 0 < Nat.kthPrimorial n := by
    induction n with
    | zero => decide
    | succ k ih =>
      rw [Nat.kthPrimorial_succ]
      exact mul_pos ih (Nat.prime_nth_prime k).pos
  omega

/-- `E 6 = 30031 = 59 * 509` is composite, so the target set is nonempty. -/
lemma euclid_six_composite : (EuclidNumbers.Euclid 6).Composite := by
  have h6 : Nat.kthPrimorial 6 = 30030 := by
    rw [Nat.kthPrimorial_succ, Nat.kthPrimorial_five, Nat.nth_prime_five_eq_thirteen]
  rw [PrimorialPrime.euclid_eq_kthPrimorial_add_one, h6]
  exact ⟨by norm_num, by norm_num⟩

/-- The reduction step: if infinitely many indices `n` admit a prime `p` with `p ^ 2 ≤ E n` and
`p ∣ E n`, then infinitely many Euclid numbers are composite. -/
lemma infinite_composite_of_infinite_proper_prime_divisor
    (h : {n : ℕ | ∃ p : ℕ, p.Prime ∧ p * p ≤ EuclidNumbers.Euclid n ∧ p ∣ EuclidNumbers.Euclid n}.Infinite) :
    {n : ℕ | (EuclidNumbers.Euclid n).Composite}.Infinite := by
  refine h.mono ?_
  rintro n ⟨p, hp, hsq, hdvd⟩
  have hd1 : 1 < p := hp.one_lt
  have hdm : p < EuclidNumbers.Euclid n := by
    have hp2 : 2 ≤ p := hp.two_le
    nlinarith
  exact composite_of_dvd hd1 hdm hdvd

/-- The target set is nonempty. -/
lemma target_nonempty : {n : ℕ | (EuclidNumbers.Euclid n).Composite}.Nonempty :=
  ⟨6, euclid_six_composite⟩

end OMA.EuclidCompositeTarget

theorem OMA.solution : type_of% @PrimorialPrime.infinitely_many_primorial_primes.variants.composite_euclid := by
  -- The open core is the infinitude of indices with a proper prime divisor of E n.
  -- Here we record the reduction: it suffices to prove that infinitude.
  refine OMA.EuclidCompositeTarget.infinite_composite_of_infinite_proper_prime_divisor ?_
  sorry
