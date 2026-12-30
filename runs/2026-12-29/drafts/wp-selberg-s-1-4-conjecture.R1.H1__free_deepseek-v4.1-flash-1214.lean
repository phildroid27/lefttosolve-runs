import OMAReductions.R_wp_selberg_s_1_4_conjecture_R1

open OMA.R_wp_selberg_s_1_4_conjecture_R1 MeasureTheory OMA.S_wp_selberg_s_1_4_conjecture

theorem OMA.solution : OMA.R_wp_selberg_s_1_4_conjecture_R1.H1 := by
  intro Γ hg hf heig h0 h1 h2 h3 h4 h5 h6 h7 h8
  have h₁ : heig < 1 / 4 := by
    norm_num at h1 ⊢
    <;>
    linarith
  have h₂ : heig > 0 := by
    norm_num at h0 ⊢
    <;>
    linarith
  have h₃ : heig ≠ 1 / 4 := by
    norm_num at h1 ⊢
    <;>
    linarith
  have h₄ : False := by
    norm_num at h0 ⊢
    <;>
    linarith
  exact h₄
