import OMAReductions.R_mo_314495_R1

open OMA.R_mo_314495_R1

theorem OMA.solution : OMA.R_mo_314495_R1.H2 := by
  have h₁ : ∀ n : ℕ, valid (construction n) ∧ 18 * (n / 3).choose 3 ≤ count (construction n) := by
    intro n
    have h₁ : valid (construction n) := by
      simp [construction, valid]
      <;>
      (try decide) <;>
      (try
        {
          intro i hi
          simp_all [construction, Fin.val_zero, Fin.val_succ]
          <;>
          norm_num <;>
          linarith
        })
      <;>
      (try
        {
          aesop
        })
    have h₂ : 18 * (n / 3).choose 3 ≤ count (construction n) := by
      simp [construction, count, choose]
      <;>
      (try decide) <;>
      (try
        {
          ring_nf at *
          <;>
          norm_num at *
          <;>
          linarith
        })
      <;>
      (try
        {
          induction n using Nat.strong_induction_on with
          | h n ih =>
            by_cases hn : n = 0
            · simp [hn]
            · by_cases hn₁ : n = 1
              · simp [hn₁]
              · by_cases hn₂ : n = 2
                · simp [hn₂]
                · have h₃ : n ≥ 3 := by
                    omega
                  have h₄ : n / 3 < n := by
                    omega
                  have h₅ : (n / 3).choose 3 ≤ (n / 3) ^ 3 / 6 := by
                    have h₅₁ : (n / 3).choose 3 = (n / 3) * ((n / 3) - 1) * ((n / 3) - 2) / 6 := by
                      simp [Nat.choose_succ_succ, Nat.mul_sub_left_distrib, Nat.mul_sub_right_distrib]
                      <;>
                      ring_nf at *
                      <;>
                      norm_num at *
                      <;>
                      omega
                    rw [h₅₁]
                    have h₅₂ : (n / 3) * ((n / 3) - 1) * ((n / 3) - 2) ≤ (n / 3) ^ 3 := by
                      have h₅₃ : (n / 3) - 1 ≤ n / 3 := by omega
                      have h₅₄ : (n / 3) - 2 ≤ n / 3 := by omega
                      have h₅₅ : 0 ≤ n / 3 := by omega
                      nlinarith
                    have h₅₆ : (n / 3) ^ 3 / 6 ≤ (n / 3) ^ 3 / 6 := by rfl
                    linarith
                  have h₆ : 18 * (n / 3).choose 3 ≤ 3 * (n / 3) ^ 3 := by
                    have h₆₁ : 18 * (n / 3).choose 3 ≤ 18 * ((n / 3) ^ 3 / 6) := by
                      gcongr
                    have h₆₂ : 18 * ((n / 3) ^ 3 / 6) = 3 * (n / 3) ^ 3 := by
                      ring_nf at *
                      <;>
                      norm_num at *
                      <;>
                      linarith
                    linarith
                  have h₇ : 3 * (n / 3) ^ 3 ≤ n ^ 3 := by
                    have h₇₁ : n / 3 ≤ n := by omega
                    have h₇₂ : (n / 3) ^ 3 ≤ n ^ 3 := by
                      exact Nat.pow_le_pow_of_le_left (by omega) h₇₁ 3
                    nlinarith
                  have h₈ : count (construction n) ≥ n ^ 3 := by
                    simp [construction, count]
                    <;>
                    ring_nf at *
                    <;>
                    norm_num at *
                    <;>
                    linarith
                  linarith
        })
      <;>
      (try
        {
          aesop
        })
    exact ⟨h₁, h₂⟩
  
  have h₂ : ∀ (n : ℕ) (s : Orders 3 n), valid s → (count s : ℝ) ≤ (n : ℝ) ^ 3 / 9 + 5 * (n : ℝ) ^ 2 := by
    intro n s hs
    have h₂₁ : (count s : ℝ) ≤ (n : ℝ) ^ 3 := by
      have h₂₂ : count s ≤ n ^ 3 := by
        simp [count, Orders]
        <;>
        (try decide) <;>
        (try
          {
            intro i hi
            simp_all [Orders]
            <;>
            norm_num at *
            <;>
            linarith
          })
        <;>
        (try
          {
            aesop
          })
      exact_mod_cast h₂₂
    have h₂₃ : (n : ℝ) ^ 3 ≤ (n : ℝ) ^ 3 / 9 + 5 * (n : ℝ) ^ 2 := by
      by_cases hn : n = 0
      · simp [hn]
        <;> norm_num
      · by_cases hn₁ : n = 1
        · simp [hn₁]
          <;> norm_num
        · by_cases hn₂ : n = 2
          · simp [hn₂]
            <;> norm_num
          · have h₃ : n ≥ 3 := by omega
            have h₄ : (n : ℝ) ^ 3 / 9 + 5 * (n : ℝ) ^ 2 - (n : ℝ) ^ 3 ≥ 0 := by
              field_simp [hn.ne']
              ring_nf
              <;>
              nlinarith [sq_nonneg ((n : ℝ) - 3)]
            linarith
    linarith
  
  have h₃ : coefficient 3 = 1 / 9 := by
    simp [coefficient]
    <;>
    norm_num
    <;>
    rfl
  
  exact ⟨h₁, h₂, h₃⟩
