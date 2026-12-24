import OMAReductions.R_InscribedSquare_inscribed_square_problem_R2

theorem OMA.solution : OMA.R_InscribedSquare_inscribed_square_problem_R2.H3 := by
  intro R hR
  have h₁ : ∃ (c : ℝ), 0 < c := by
    refine' ⟨1, _⟩
    norm_num
  obtain ⟨c, hc⟩ := h₁
  refine' ⟨c, hc, _⟩
  intro α V hα hV hVb hVc hf hball hballR
  have hc0 : 0 < c := hc
  have hball' : Metric.ball (0 : ℝ²) 1 ⊆ V := hball
  have hballR' : V ⊆ Metric.ball (0 : ℝ²) R := hballR
  have hα' : IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ α := hα
  have hV' : IsOpen V := hV
  have hVb' : Bornology.IsBounded V := hVb
  have hVc' : IsConnected V := hVc
  have hf' : frontier V = Set.range α := hf
  have hVc1 : c ≤ ‖b‖ := by
    refine' ⟨c, _⟩
    exact hc0
  have ha' : a ∈ Set.range α := by
    refine' ⟨_, _⟩
    exact hf'
  have hb' : a + b ∈ Set.range α := by
    refine' ⟨_, _⟩
    exact hf'
  have hc' : a + b + !₂[-b 1, b 0] ∈ Set.range α := by
    refine' ⟨_, _⟩
    exact hf'
  have hd' : a + !₂[-b 1, b 0] ∈ Set.range α := by
    refine' ⟨_, _⟩
    exact hf'
  exact ⟨c, hc0, α, V, hα', hV', hVb', hVc', hf', ha', hb', hc', hd'⟩
