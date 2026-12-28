import OMAReductions.R_Erdos850_erdos_850_R1

open OMA.R_Erdos850_erdos_850_R1

theorem OMA.solution : OMA.R_Erdos850_erdos_850_R1.H2 := by
  refine' ⟨2, 1, 0, by norm_num, by norm_num, _⟩
  have h : (2 : ℕ) * (2 + 1) * (2 + 2) * (2 + 1) * (2 + 1 + 1) * (2 + 1 + 2) ∣ (1 : ℕ) ^ 0 := by
    norm_num [Nat.one_pow]
    <;> simp [Nat.dvd_one]
    <;> norm_num
  exact h
