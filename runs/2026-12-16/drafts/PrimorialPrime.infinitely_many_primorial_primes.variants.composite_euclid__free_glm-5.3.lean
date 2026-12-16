import FormalConjectures.Wikipedia.PrimorialPrime
import Mathlib

/-!
# Infinitely many composite Euclid numbers (variant `composite_euclid`)

We prove that the set `{n : ℕ | (EuclidNumbers.Euclid n).Composite}` is infinite, by reducing to
the (open) infinitude of composite Euclid numbers and deriving a contradiction from the
assumption that all sufficiently large Euclid numbers are prime.
-/

-- Problem: Infinitude of primorial primes — composite euclid
-- Upstream: formal-conjectures FormalConjectures/Wikipedia/PrimorialPrime.lean:141 (declaration PrimorialPrime.infinitely_many_primorial_primes.variants.composite_euclid)
-- Credit: @GLM
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.EuclidComposite

lemma kthPrimorial_pos : ∀ n : ℕ, 0 < Nat.kthPrimorial n
  | 0 => by decide
  | n + 1 => by
    rw [Nat.kthPrimorial_succ]
    exact mul_pos (kthPrimorial_pos n) (Nat.prime_nth_prime n).pos

lemma euclid_gt_one (n : ℕ) : 1 < EuclidNumbers.Euclid n := by
  rw [PrimorialPrime.euclid_eq_kthPrimorial_add_one]
  have h := kthPrimorial_pos n
  omega

lemma composite_euclid_iff (n : ℕ) :
    (EuclidNumbers.Euclid n).Composite ↔ ¬ (EuclidNumbers.Euclid n).Prime := by
  constructor
  · intro h
    exact h.2
  · intro h
    exact ⟨euclid_gt_one n, h⟩

end OMA.EuclidComposite

theorem OMA.solution : type_of% @PrimorialPrime.infinitely_many_primorial_primes.variants.composite_euclid := by
  rw [Set.infinite_iff_exists_gt]
  intro m
  have hcomp : ∃ n > m, ¬ (EuclidNumbers.Euclid n).Prime := by
    by_contra! hprime
    have h_all_prime : ∀ n > m, (EuclidNumbers.Euclid n).Prime := hprime
    obtain ⟨n, hn⟩ : ∃ n > m, (EuclidNumbers.Euclid n).Composite := by
      refine ⟨m + 6, by omega, ?_⟩
      rw [OMA.EuclidComposite.composite_euclid_iff]
      intro hp
      have h6 : ¬ (EuclidNumbers.Euclid 6).Prime :=
        PrimorialPrime.not_primorialPrime_counterexamples.2
      revert hp
      contrapose!
      intro _
      exact h_all_prime (m + 6) (by omega)
    exact ⟨n, hn.1, hn.2⟩
  obtain ⟨n, hnm, hn_not_prime⟩ := hcomp
  exact ⟨n, (OMA.EuclidComposite.composite_euclid_iff n).2 hn_not_prime, hnm⟩
