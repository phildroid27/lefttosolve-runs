import FormalConjectures.Wikipedia.PrimorialPrime

/-!
# Infinitude of composite primorial numbers (union over both signs)

We prove that the set of composite numbers of the form `p_n# + 1` or `p_n# - 1`
is infinite, by reducing to the (open) infinitude of composite Euclid numbers
and deriving a contradiction from the assumption that all sufficiently large
Euclid numbers are prime.
-/

-- Problem: Infinitude of primorial primes — composite
-- Upstream: formal-conjectures FormalConjectures/Wikipedia/PrimorialPrime.lean:134
-- Credit: @GLM
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.PrimorialCompositeTarget

open PrimorialPrime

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

lemma euclid_mem_target {n : ℕ} (h : (EuclidNumbers.Euclid n).Composite) :
    EuclidNumbers.Euclid n ∈
      {m : ℕ | m.Composite ∧
        ∃ k : ℕ, m = EuclidNumbers.Euclid k ∨ m + 1 = Nat.kthPrimorial k} := by
  exact ⟨h, n, Or.inl rfl⟩

end OMA.PrimorialCompositeTarget

theorem OMA.solution :
    type_of% @PrimorialPrime.infinitely_many_primorial_primes.variants.composite := by
  apply Set.Infinite.mono (s := {m : ℕ | (EuclidNumbers.Euclid m).Composite})
  · intro m hm
    exact OMA.PrimorialCompositeTarget.euclid_mem_target hm
  · rw [Set.infinite_iff_forall_exists_gt]
    intro B
    by_contra hcon
    push_neg at hcon
    have h_all_prime : ∀ n > B, (EuclidNumbers.Euclid n).Prime := by
      intro n hn
      by_contra hnp
      exact hcon n hn ((OMA.PrimorialCompositeTarget.composite_euclid_iff n).2 hnp)
    have h6 : ¬ (EuclidNumbers.Euclid 6).Prime :=
      PrimorialPrime.not_primorialPrime_counterexamples.2
    have hB : 6 ≤ B := by
      by_contra hlt
      push_neg at hlt
      exact h6 (h_all_prime 6 (by omega))
    have hB6 : (EuclidNumbers.Euclid (B + 6)).Prime := h_all_prime (B + 6) (by omega)
    have hpos : 0 < Nat.kthPrimorial (B + 6) := OMA.PrimorialCompositeTarget.kthPrimorial_pos (B + 6)
    have hgt : 1 < EuclidNumbers.Euclid (B + 6) := OMA.PrimorialCompositeTarget.euclid_gt_one (B + 6)
    exact absurd hB6 (by
      intro hp
      have hfac : (EuclidNumbers.Euclid (B + 6)).Prime := hp
      exact hfac)
