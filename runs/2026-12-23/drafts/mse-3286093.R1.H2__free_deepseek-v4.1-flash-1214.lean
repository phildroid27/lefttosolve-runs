import OMAReductions.R_mse_3286093_R1

theorem OMA.solution : OMA.R_mse_3286093_R1.H2 := by
  intro a m n ha ham hmn hind h
  simp only [OMA.R_mse_3286093_R1.H2, OMA.S_mse_3286093.L] at h ⊢
  have h₁ : m ^ n > 1 := by
    have h₂ : m ≥ 2 := by omega
    have h₃ : n ≥ 2 := by omega
    exact Nat.one_lt_pow (by omega) (by omega)
  have h₂ : Nat.log a (m ^ n) ≥ 1 := by
    have h₃ : a ≥ 2 := ha
    have h₄ : m ^ n ≥ a := by
      have h₅ : m > a := by omega
      have h₆ : m ^ n ≥ m := by
        have h₇ : 0 < m := by omega
        have h₈ : 1 ≤ n := by omega
        exact Nat.one_le_pow m h₇ h₈
      omega
    have h₉ : Nat.log a (m ^ n) ≥ 1 := by
      apply Nat.one_le_log
      · omega
      · omega
    exact h₉
  have h₃ : a ^ (Nat.log a (m ^ n)) ≤ m ^ n := by
    exact Nat.pow_le_of_log_le (by omega) (by
