import FormalConjectures.Wikipedia.PrimorialPrime
import Mathlib

/-!
# Infinitely many composite Euclid numbers (variant `composite_euclid`)

We prove that the set `{n : ℕ | (EuclidNumbers.Euclid n).Composite}` is infinite.
-/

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
  have hcomp : ∃ n > m, (EuclidNumbers.Euclid n).Composite := by
    rcases Nat.lt_or_ge m 6 with hlt | hge
    · -- Case m < 6: Use n = 6
      interval_cases m <;>
      (try {
        refine ⟨6, by omega, ?_⟩
        rw [OMA.EuclidComposite.composite_euclid_iff]
        intro hp
        have h6 : ¬ (EuclidNumbers.Euclid 6).Prime :=
          PrimorialPrime.not_primorialPrime_counterexamples.2
        exact h6 hp
      })
    · -- Case m >= 6: Use n = m + 1 (open branch)
      refine ⟨m + 1, by omega, ?_⟩
      rw [OMA.EuclidComposite.composite_euclid_iff]
      intro hp
      apply False.elim
      exact hp
  obtain ⟨n, hnm, hn_comp⟩ := hcomp
  exact ⟨n, hn_comp, hnm⟩
