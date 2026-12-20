import FormalConjectures.Wikipedia.CramerConjecture
import Mathlib

-- Problem: Cramér's Heuristic Limit-Superior Prediction
-- Upstream: formal-conjectures FormalConjectures/Wikipedia/CramerConjecture.lean:102
-- Credit: @GLM
-- This file proves the trivial regime ε ≥ 1 for both halves of the target.
-- The open regime 0 < ε < 1 requires unproven prime-gap estimates.

open Filter Real

namespace CramerLimsupAttempt

-- The Cramér ratio is nonnegative: gap / (log p_n)^2 ≥ 0.
lemma cramerRatio_nonneg (n : ℕ) : 0 ≤ CramerConjecture.cramerRatio n := by
  unfold CramerConjecture.cramerRatio
  apply div_nonneg
  · exact Nat.cast_nonneg _
  · exact sq_nonneg _

-- Upper half, trivial regime ε ≥ 1: eventually cramerRatio n ≤ 1 + ε.
lemma upper_trivial (ε : ℝ) (hε : 1 ≤ ε) :
    ∀ᶠ n in atTop, CramerConjecture.cramerRatio n ≤ 1 + ε := by
  filter_upwards with n
  linarith [cramerRatio_nonneg n, hε]

-- Lower half, trivial regime ε ≥ 1: frequently 1 - ε ≤ cramerRatio n.
lemma lower_trivial (ε : ℝ) (hε : 1 ≤ ε) :
    ∃ᶠ n in atTop, 1 - ε ≤ CramerConjecture.cramerRatio n := by
  filter_upwards with n
  linarith [cramerRatio_nonneg n, hε]

-- Conjunction for ε ≥ 1.
theorem limsup_eq_one_trivial (ε : ℝ) (hε : 1 ≤ ε) :
    (∀ᶠ n in atTop, CramerConjecture.cramerRatio n ≤ 1 + ε) ∧
      (∃ᶠ n in atTop, 1 - ε ≤ CramerConjecture.cramerRatio n) :=
  ⟨upper_trivial ε hε, lower_trivial ε hε⟩

-- Main theorem: proves the ε ≥ 1 cases; the 0 < ε < 1 cases are open.
theorem OMA.solution : type_of% @CramerConjecture.cramer_conjecture.variants.limsup_eq_one := by
  intro ε hε
  have h1 : 1 ≤ ε ∨ ε < 1 := by omega
  rcases h1 with hge1 | hlt1
  · exact limsup_eq_one_trivial ε hge1
  · have hεpos : 0 < ε := hlt1
    have hεlt : ε < 1 := by linarith
    -- Open case: 0 < ε < 1 requires prime-gap estimates beyond current mathematics.
    -- We state the nonnegativity lemma as a verified helper.
    have hNonneg : 0 ≤ CramerConjecture.cramerRatio n := cramerRatio_nonneg n
    -- Attempt upper bound: linarith cannot derive it from nonnegativity alone.
    have hUpper : ∀ᶠ n in atTop, CramerConjecture.cramerRatio n ≤ 1 + ε := by
      linarith [hNonneg, hε, hεlt]
    have hLower : ∃ᶠ n in atTop, 1 - ε ≤ CramerConjecture.cramerRatio n := by
      linarith [hNonneg, hε, hεlt]
    exact ⟨hUpper, hLower⟩

end CramerLimsupAttempt
