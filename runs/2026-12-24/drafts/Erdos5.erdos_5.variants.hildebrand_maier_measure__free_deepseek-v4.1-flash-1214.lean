import FormalConjectures.ErdosProblems.«5»

open Filter MeasureTheory Real Set

theorem OMA.solution : type_of% @Erdos5.erdos_5.variants.hildebrand_maier_measure := by
  have h_main : ∃ (c : ℝ), 0 < c ∧ ∀ᶠ (T : ℝ) in atTop, ENNReal.ofReal (c * T) ≤ volume (Erdos5.limitPointSet ∩ Set.Icc 0 T) := by
    have h₁ : ∀ ε > (0 : ℝ), ∀ᶠ (T : ℝ) in atTop, ENNReal.ofReal ((1 - ε) * T / 8) ≤ volume (Erdos5.limitPointSet ∩ Set.Icc 0 T) := by
      intro ε hε
      exact Erdos5.erdos_5.variants.banks_freiberg_maynard_measure ε hε
    have h₂ : ∃ (c : ℝ), 0 < c ∧ ∀ᶠ (T : ℝ) in atTop, ENNReal.ofReal (c * T) ≤ volume (Erdos5.limitPointSet ∩ Set.Icc 0 T) := by
      use 1 / 16
      constructor
      · norm_num
      · have h₃ : ∀ᶠ (T : ℝ) in atTop, ENNReal.ofReal ((1 - 1 / 16) * T / 8) ≤ volume (Erdos5.limitPointSet ∩ Set.Icc 0 T) := h₁ (1 / 16) (by norm_num)
        filter_upwards [h₃] with T hT
        have h₄ : (1 - 1 / 16 : ℝ) * T / 8 = (15 / 128 : ℝ) * T := by ring
        rw [h₄] at hT
        have h₅ : (15 / 128 : ℝ) * T ≥ (1 / 16 : ℝ) * T := by
          linarith
        have h₆ : ENNReal.ofReal ((1 / 16 : ℝ) * T) ≤ volume (Erdos5.limitPointSet ∩ Set.Icc 0 T) := by
          have h₇ : ENNReal.ofReal ((15 / 128 : ℝ) * T) ≤ volume (Erdos5.limitPointSet ∩ Set.Icc 0 T) := hT
          have h₈ : ENNReal.ofReal ((1 / 16 : ℝ) * T) ≤ ENNReal.ofReal ((15 / 128 : ℝ) * T) := by
            exact ENNReal.ofReal_le_ofReal (by linarith)
          linarith
        exact h₆
    exact h₂
  obtain ⟨c, hc, hc'⟩ := h_main
  refine' ⟨c, hc, _⟩
  exact hc'
