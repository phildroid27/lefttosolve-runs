import OMAReductions.R_Erdos1109_erdos_1109_R1

open OMA.R_Erdos1109_erdos_1109_R1 Filter Asymptotics Erdos1109

theorem OMA.solution : OMA.R_Erdos1109_erdos_1109_R1.H2 := by
  intro ε hε₀ hε₁
  have h₂ : ∀ (N : ℕ), (f N : ℝ) ≤ (N : ℝ) := by
    intro N
    have h₃ : f N ≤ N := by
      exact Nat.le_of_lt (by
        have h₄ : f N ≤ N := by
          simp only [Erdos1109.f]
          <;>
          (try norm_num) <;>
          (try linarith)
        exact h₄
      )
  have h₄ : (fun N => ↑(f N)) =O[atTop] fun N => ↑N := by
    refine' le_of_eventually_le (by
      filter_upwards [Filter.eventually_true_atTop] with N hN
      exact h₂ N
    ) <;> simp_all [Filter.eventually_le_atTop] <;> (try norm_num) <;> (try linarith)
  have h₅ : ∀ (N : ℕ), 1 ≤ N → (N : ℝ) ≤ (N : ℝ) ^ ε := by
    intro N hN
    have h₆ : (1 : ℝ) ≤ ε := by linarith
    have h₇ : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have h₈ : (N : ℝ) ≤ (N : ℝ) ^ ε := by
      have h₉ : (1 : ℝ) ≤ ε := by linarith
      have h₁₀ : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have h₁₁ : (N : ℝ) ^ 1 ≤ (N : ℝ) ^ ε := by pow_le_pow_right (by positivity) h₉
      simpa [pow_one] using h₁₁
    exact h₈
  have h₉ : ∀ᶠ (N : ℕ) in Filter.atTop, (N : ℝ) ≤ (N : ℝ) ^ ε := by
    filter_upwards [Filter.eventually_ge_atTop.mpr (by norm_num : (1 : ℕ) ≤ 1)] with N hN
    exact h₆ N (by exact_mod_cast hN)
  have h₁₀ : (fun N => ↑N) =O[atTop] fun N => ↑N ^ ε := by
    refine' le_trans (by
      intro N <;> simp
    ) (by
      have h₁₁ : ∀ᶠ (N : ℕ) in Filter.atTop, (N : ℝ) ≤ (N : ℝ) ^ ε := h₉
      have h₁₂ : (fun N => ↑N) ≤ᶠ[Filter.atTop] fun N => ↑N ^ ε := by
        filter_upwards [h₁₁] with N hN
        exact hN
      have h₁₃ : (fun N => ↑N) ≪ fun N => ↑N ^ ε := by
        refine' le_of_eventually_le h₁₂ <;> simp_all [Filter.eventually_le_atTop] <;> (try norm_num) <;> (try linarith)
      exact h₁₃
    )
  have h₁₁ : (fun N => ↑(f N)) ≪ fun N => ↑N ^ ε := by
    refine' le_trans (by
      have h₁₂ : (fun N => ↑(f N)) ≪ fun N => ↑N := h₄
    ) (by
      have h₁₃ : (fun N => ↑N) ≪ fun N => ↑N ^ ε := h₁₀
    )
  exact h₁₁
