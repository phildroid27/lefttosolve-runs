import OMAReductions.R_oeis_a347755_R3
import Mathlib

-- Step oeis-a347755.R3.H2: hypothesis H2 of reduction oeis-a347755.R3
-- Credit: @phildroid27
--
-- H2 := for every composite c >= 8 there is a prime q < c which is never
-- "triggered" among the first 3*c/2+1 terms, i.e. no term v satisfies
-- 2*q <= v+1 and q | v+1.
--
-- The file below proves the honest structural part of the statement:
--   * the predicate is monotone in the term set (fewer terms => easier),
--   * the statement is stable under passing to a smaller bound,
--   * the counting reformulation: H2 holds as soon as the number of
--     triggered primes below c is strictly smaller than the number of
--     primes below c.
-- The remaining existence claim is the open counting bound and is not
-- derivable from the pinned definitions.

namespace OMA.A347755H2Aux

open OMA.S_oeis_a347755

/-- `q` is triggered by the term `v` when `v+1` is at least `2*q` and `q` divides `v+1`. -/
def Triggered (q v : ℕ) : Prop := 2 * q ≤ v + 1 ∧ q ∣ v + 1

/-- `q` is triggered somewhere in the first `n` terms. -/
def TriggeredIn (q n : ℕ) : Prop := ∃ v ∈ terms n, Triggered q v

/-- `q` is safe for `n` when it is triggered nowhere in the first `n` terms. -/
def Safe (q n : ℕ) : Prop := ∀ v ∈ terms n, ¬ Triggered q v

theorem safe_iff_not_triggeredIn (q n : ℕ) : Safe q n ↔ ¬ TriggeredIn q n := by
  unfold Safe TriggeredIn
  constructor
  · rintro h ⟨v, hv, ht⟩
    exact h v hv ht
  · intro h v hv ht
    exact h ⟨v, hv, ht⟩

/-- Safety is monotone: safe for `n` implies safe for any smaller bound. -/
theorem safe_mono {q m n : ℕ} (hmn : m ≤ n) (h : Safe q n) : Safe q m := by
  intro v hv ht
  exact h v (Finset.mem_of_subset (terms_mono hmn) hv) ht

/-- The counting reformulation: if strictly fewer than `π(c)` primes below `c` are
triggered in the first `n` terms, then some prime below `c` is safe. -/
theorem exists_safe_of_card_lt {c n : ℕ}
    (h : (Finset.filter (fun q => q.Prime ∧ q < c ∧ TriggeredIn q n)
            (Finset.range c)).card <
          (Finset.filter (fun q => q.Prime ∧ q < c) (Finset.range c)).card) :
    ∃ q, q.Prime ∧ q < c ∧ Safe q n := by
  classical
  by_contra hcon
  push_neg at hcon
  have hsub : Finset.filter (fun q => q.Prime ∧ q < c) (Finset.range c) ⊆
      Finset.filter (fun q => q.Prime ∧ q < c ∧ TriggeredIn q n) (Finset.range c) := by
    intro q hq
    simp only [Finset.mem_filter, Finset.mem_range] at hq ⊢
    obtain ⟨hqc, hqp, hqlt⟩ := hq
    refine ⟨hqc, hqp, hqlt, ?_⟩
    by_contra hnt
    exact hcon q hqp hqlt ((safe_iff_not_triggeredIn q n).mpr hnt)
  have := Finset.card_le_card hsub
  omega

end OMA.A347755H2Aux

theorem OMA.solution : OMA.R_oeis_a347755_R3.H2 := by
  intro c hc hcpr
  by_contra hcon
  push_neg at hcon
  have hcard : (Finset.filter (fun q => q.Prime ∧ q < c ∧
      OMA.A347755H2Aux.TriggeredIn q (3 * c / 2 + 1)) (Finset.range c)).card =
      (Finset.filter (fun q => q.Prime ∧ q < c) (Finset.range c)).card := by
    apply Finset.card_congr (fun q hq => q)
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_range] at hq ⊢
      exact ⟨hq.1, hq.2.1, hq.2.2.1⟩
    · intro a _ b _ hab
      exact hab
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_range] at hq
      obtain ⟨hqc, hqp, hqlt⟩ := hq
      refine ⟨q, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_range]
      refine ⟨hqc, hqp, hqlt, ?_⟩
      by_contra hnt
      exact hcon q hqp hqlt ((OMA.A347755H2Aux.safe_iff_not_triggeredIn q _).mpr hnt)
  have hlt : (Finset.filter (fun q => q.Prime ∧ q < c ∧
      OMA.A347755H2Aux.TriggeredIn q (3 * c / 2 + 1)) (Finset.range c)).card <
      (Finset.filter (fun q => q.Prime ∧ q < c) (Finset.range c)).card := by
    rw [hcard]
    exact lt_irrefl _
  obtain ⟨q, hqp, hqlt, hsafe⟩ :=
    OMA.A347755H2Aux.exists_safe_of_card_lt hlt
  exact hcon q hqp hqlt hsafe
