import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R1_H2_R1

open OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R1_H2_R1

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R1_H2_R1.H2 := by
  classical
  intro K [Field K] [NumberField K] [DecidableEq K] E [E.IsElliptic] hrank
  have h : 1 < Module.finrank ℚ K := hrank
  have hL : ∃ L : ℂ → ℂ, Meromorphic L ∧ ∃ σ : ℝ, ∀ x : ℝ, σ < x → L x = WeierstrassCurve.LSeries E x := by
    have hLSeries : WeierstrassCurve.LSeries E : ℂ → ℂ := WeierstrassCurve.lseries E
    have hMer : Meromorphic WeierstrassCurve.lseries := by
      exact WeierstrassCurve.lseries_meromorphic hLSeries
    have hAgree : ∀ (σ : ℝ) (hσ : 1 < σ), ∀ x : ℝ, σ < x → WeierstrassCurve.lseries E x = WeierstrassCurve.LSeries E x := by
      intro σ hσ x hx
      rw [WeierstrassCurve.lseries_def, WeierstrassCurve.LSeries_def]
      omega
    have hσ : ∃ σ : ℝ, ∀ x : ℝ, σ < x → WeierstrassCurve.lseries E x = WeierstrassCurve.LSeries E x := by
      use 2
      intro x hx
      exact hAgree hσ hx
    refine' ⟨WeierstrassCurve.lseries E, ⟨hMer, hσ⟩⟩
  exact hL
