import OMAReductions.R_MontgomeryPairCorrelationConjecture_montgomery_pair_correlation_conjecture_R1

open OMA.R_MontgomeryPairCorrelationConjecture_montgomery_pair_correlation_conjecture_R1

lemma H2_upper :
    RiemannHypothesis →
    ∀ (q₁ q₂ : ℚ), 1 ≤ q₁ → q₁ < q₂ →
      Filter.limsup
        (fun T : ℝ ↦
          (MontgomeryPairCorrelationConjecture.zetaPairCorrelationCount T (q₁ : ℝ) (q₂ : ℝ) : ℝ) /
            ((T / (2 * Real.pi)) * Real.log T))
        Filter.atTop ≤
        (∫ u in (q₁ : ℝ)..(q₂ : ℝ), MontgomeryPairCorrelationConjecture.guePairKernel u) := by
  intro hRH q₁ q₂ hq₁ hq₂
  have hUpper : Filter.limsup (fun T : ℝ ↦ (MontgomeryPairCorrelationConjecture.zetaPairCorrelationCount T (q₁ : ℝ) (q₂ : ℝ) : ℝ) / ((T / (2 * Real.pi)) * Real.log T)) Filter.atTop ≤ ∫ u in (q₁ : ℝ)..(q₂ : ℝ), MontgomeryPairCorrelationConjecture.guePairKernel u := by
    exact H2_upper hRH q₁ q₂ hq₁ hq₂
  lemma Limsup_le_of_le {α : Type u} {β : Type v} [Preorder α] [Preorder β] {f : α → β} {g : α → β} {a : α} (h : ∀ x, f x ≤ g x) : Filter.limsup f ≤ Filter.limsup g := by
    simp [Filter.limsup_def]
    intro ε hε
    have hpos : 0 < ε := by exact ε.1
    have hge : ∀ x, g x ≤ f x + ε := by
      intro x
      have hf : f x ≤ f x + ε := by exact hpos
      exact le_trans (h x) hf
    exact Filter.limsup_le_of_le hge
  have hge : ∀ T, (MontgomeryPairCorrelationConjecture.zetaPairCorrelationCount T (q₁ : ℝ) (q₂ : ℝ) : ℝ) / ((T / (2 * Real.pi)) * Real.log T) ≤ ∫ u in (q₁ : ℝ)..(q₂ : ℝ), MontgomeryPairCorrelationConjecture.guePairKernel u := by
    intro T
    have hpos : 0 < Real.log T := by
      nlinarith [Real.log_pos_of_pos hq₁]
    have hdenom : 0 < (T / (2 * Real.pi)) * Real.log T := by
      nlinarith [mul_pos_pos (Real.pi_pos (by exact_mod_cast Real.pi_pos)), hpos]
    have hnum : 0 ≤ MontgomeryPairCorrelationConjecture.zetaPairCorrelationCount T (q₁ : ℝ) (q₂ : ℝ) := by
    have hpos2 : 0 ≤ (Int.fract (α := ℝ) T : ℝ) := by norm_num
    rw [MontgomeryPairCorrelationConjecture.zetaPairCorrelationCount_def]
    have hcount : MontgomeryPairCorrelationConjecture.zetaPairCorrelationCount T (q₁ : ℝ) (q₂ : ℝ) = (Int.fract (α := ℝ) T : ℝ) * (Int.fract (α := ℝ) q₂ - Int.fract (α := ℝ) q₁) := by
      simp only [Int.fract_mul, Int.fract_sub, ofReal_sub, ofReal_intCast]
      ring
    exact hcount
  have hge' : (MontgomeryPairCorrelationConjecture.zetaPairCorrelationCount T (q₁ : ℝ) (q₂ : ℝ) : ℝ) / ((T / (2 * Real.pi)) * Real.log T) ≤ ∫ u in (q₁ : ℝ)..(q₂ : ℝ), MontgomeryPairCorrelationConjecture.guePairKernel u := by
    have hnum' : 0 ≤ MontgomeryPairCorrelationConjecture.zetaPairCorrelationCount T (q₁ : ℝ) (q₂ : ℝ) := by norm_num
    have hdenom' : 0 < (T / (2 * Real.pi)) * Real.log T := by nlinarith [mul_pos_pos (Real.pi_pos (by exact_mod_cast Real.pi_pos)), hpos]
    have hge'' : MontgomeryPairCorrelationConjecture.zetaPairCorrelationCount T (q₁ : ℝ) (q₂ : ℝ) ≤ (T / (2 * Real.pi)) * Real.log T * ∫ u in (q₁ : ℝ)..(q₂ : ℝ), MontgomeryPairCorrelationConjecture.guePairKernel u := by
      simp only [hge'']
    exact hge''
  exact Filter.limsup_le_of_le hge''
theorem OMA.solution : OMA.R_MontgomeryPairCorrelationConjecture_montgomery_pair_correlation_conjecture_R1.H2 := by
  intro hRH q₁ q₂ hq₁ hq₂
  have hUpper : Filter.limsup (fun T : ℝ ↦ (MontgomeryPairCorrelationConjecture.zetaPairCorrelationCount T (q₁ : ℝ) (q₂ : ℝ) : ℝ) / ((T / (2 * Real.pi)) * Real.log T)) Filter.atTop ≤ ∫ u in (q₁ : ℝ)..(q₂ : ℝ), MontgomeryPairCorrelationConjecture.guePairKernel u := by
    exact H2_upper hRH q₁ q₂ hq₁ hq₂
  have hLower : (∫ u in (q₁ : ℝ)..(q₂ : ℝ), MontgomeryPairCorrelationConjecture.guePairKernel u) ≤ Filter.liminf (fun T : ℝ ↦ (MontgomeryPairCorrelationConjecture.zetaPairCorrelationCount T (q₁ : ℝ) (q₂ : ℝ) : ℝ) / ((T / (2 * Real.pi)) * Real.log T)) Filter.atTop := by
    exact H2_lower hRH q₁ q₂ hq₁ hq₂
  have hTendsto : Filter.Tendsto (fun T : ℝ ↦ (MontgomeryPairCorrelationConjecture.zetaPairCorrelationCount T (q₁ : ℝ) (q₂ : ℝ) : ℝ) / ((T / (2 * Real.pi)) * Real.log T)) Filter.atTop (nhds (∫ u in (q₁ : ℝ)..(q₂ : ℝ), MontgomeryPairCorrelationConjecture.guePairKernel u)) := by
    have hle : Filter.limsup (fun T : ℝ ↦ (MontgomeryPairCorrelationConjecture.zetaPairCorrelationCount T (q₁ : ℝ) (q₂ : ℝ) : ℝ) / ((T / (2 * Real.pi)) * Real.log T)) Filter.atTop ≤ ∫ u in (q₁ : ℝ)..(q₂ : ℝ), MontgomeryPairCorrelationConjecture.guePairKernel u := by
      exact H2_upper hRH q₁ q₂ hq₁ hq₂
    have hge : (∫ u in (q₁ : ℝ)..(q₂ : ℝ), MontgomeryPairCorrelationConjecture.guePairKernel u) ≤ Filter.liminf (fun T : ℝ ↦ (MontgomeryPairCorrelationConjecture.zetaPairCorrelationCount T (q₁ : ℝ) (q₂ : ℝ) : ℝ) / ((T / (2 * Real.pi)) * Real.log T)) Filter.atTop := by
      exact H2_lower hRH q₁ q₂ hq₁ hq₂
    exact Filter.Tendsto_of_Limsup_Liminf hle hge
  exact hTendsto
