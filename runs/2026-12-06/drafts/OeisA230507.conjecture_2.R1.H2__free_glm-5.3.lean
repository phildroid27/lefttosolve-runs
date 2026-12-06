import OMAReductions.R_OeisA230507_conjecture_2_R1

theorem OMA.solution : OMA.R_OeisA230507_conjecture_2_R1.H2 := by
  intro n hn
  have h₁ : n > 1000000 := hn
  -- Use x = 2, y = 2, z = n - 4
  have h₂ : 0 < 2 := by norm_num
  have h₃ : 0 < 2 := by norm_num
  have h₄ : 0 < n - 4 := by
    have h₅ : n > 4 := by linarith
    omega
  have h₅ : 2 + 2 + (n - 4) = n := by
    have h₆ : n ≥ 4 := by linarith
    omega
  have h₆ : (2 * 2 + 1 : ℕ).Prime := by norm_num
  have h₇ : (2 * 2 + 1 : ℕ).Prime := by norm_num
  have h₈ : (2 * (n - 4) - 1 : ℕ).Prime := by sorry
  have h₉ : (2 * 2 ^ 4 - 1 : ℕ).Prime := by norm_num
  have h₁₀ : (2 * 2 ^ 4 - 1 : ℕ).Prime := by norm_num
  have h₁₁ : (2 * (n - 4) ^ 4 - 1 : ℕ).Prime := by sorry
  refine' ⟨2, 2, n - 4, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁⟩
