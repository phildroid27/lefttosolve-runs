import OMAReductions.R_oeis_a090698_R1

open OMA.R_oeis_a090698_R1 OMA.S_oeis_a090698

theorem OMA.solution : OMA.R_oeis_a090698_R1.H2 := by
  intro p n hp h₁ h₂ h₃
  by_contra h₄
  have h₅ : (2 ^ (p - 1) - 3).Prime := h₄
  have h₆ : p ≥ 2 := Nat.Prime.two_le hp
  have h₇ : p - 1 ≥ 1 := by omega
  have h₈ : p - 1 = 2 * n ^ 2 := by
    have h₁₀ : p = 2 * n ^ 2 + 1 := h₁
    omega
  have h₉ : 2 ^ (p - 1) - 3 = 2 ^ (2 * n ^ 2) - 3 := by rw [h₈]
  rw [h₉] at h₅
  have h₁₀ : n % 5 ≠ 2 := h₂
  have h₁₁ : n % 5 ≠ 3 := h₃
  have h₁₂ : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 4 := by
    have h₁₃ : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
    rcases h₁₃ with (h₁₃ | h₁₃ | h₁₃ | h₁₃ | h₁₃)
    · exact Or.inl h₁₃
    · exact Or.inr (Or.inl h₁₃)
    · exfalso; exact h₁₀ h₁₃
    · exfalso; exact h₁₁ h₁₃
    · exact Or.inr (Or.inr h₁₃)
  have h₁₃ : n % 3 = 0 := by
    by_contra h₁₄
    have h₁₅ : n % 3 = 1 ∨ n % 3 = 2 := by
      have h₁₆ : n % 3 < 3 := Nat.mod_lt n (by norm_num)
      omega
    rcases h₁₅ with (h₁₅ | h₁₅)
    · -- n % 3 = 1
      have h₁₆ : p % 3 = 0 := by
        have h₁₇ : p = 2 * n ^ 2 + 1 := h₁
        have h₁₈ : n % 3 = 1 := h₁₅
        have h₁₉ : n ^ 2 % 3 = 1 := by
          have h₂₀ : n % 3 = 1 := h₁₈
          have h₂₁ : n ^ 2 % 3 = 1 := by
            norm_num [pow_two, Nat.mul_mod, Nat.add_mod, Nat.mod_mod]
            <;> omega
          exact h₂₁
        omega
      have h₂₀ : 3 ∣ p := by
        omega
      have h₂₁ : p = 3 := by
        have h₂₂ : 3 ≤ p := Nat.le_of_dvd (by omega) h₂₀
        have h₂₃ : p ≠ 3 := by
          intro h₂₄
          rw [h₂₄] at h₁
          have h₂₅ : n = 1 := by
            nlinarith
          omega
        have h₂₄ : p = 3 := by
          have h₂₅ : p % 2 = 1 := by
            have h₂₆ : p = 2 * n ^ 2 + 1 := h₁
            omega
          have h₂₆ : p ≠ 2 := by
            intro h₂₇
            rw [h₂₇] at h₁
            nlinarith
          have h₂₇ : p = 3 := by
            have h₂₈ : p % 2 = 1 := h₂₅
            have h₂₉ : p ≥ 3 := by omega
            interval_cases p <;> norm_num at h₁ ⊢ <;>
              (try omega) <;>
              (try {
                nlinarith
              }) <;>
              (try {
                simp_all [Nat.Prime]
                <;> omega
              })
          exact h₂₇
        exact h₂₄
      have h₂₂ : p - 1 = 2 := by omega
      have h₂₃ : 2 ^ (p - 1) - 3 = 1 := by
        norm_num [h₂₂]
      rw [h₂₃] at h₅
      norm_num at h₅
    · -- n % 3 = 2
      have h₁₆ : p % 3 = 0 := by
        have h₁₇ : p = 2 * n ^ 2 + 1 := h₁
        have h₁₈ : n % 3 = 2 := h₁₅
        have h₁₉ : n ^ 2 % 3 = 1 := by
          have h₂₀ : n % 3 = 2 := h₁₈
          have h₂₁ : n ^ 2 % 3 = 1 := by
            norm_num [pow_two, Nat.mul_mod, Nat.add_mod, Nat.mod_mod]
            <;> omega
          exact h₂₁
        omega
      have h₂₀ : 3 ∣ p := by
        omega
      have h₂₁ : p = 3 := by
        have h₂₂ : 3 ≤ p := Nat.le_of_dvd (by omega) h₂₀
        have h₂₃ : p ≠ 3 := by
          intro h₂₄
          rw [h₂₄] at h₁
          have h₂₅ : n = 1 := by
            nlinarith
          omega
        have h₂₄ : p = 3 := by
          have h₂₅ : p % 2 = 1 := by
            have h₂₆ : p = 2 * n ^ 2 + 1 := h₁
            omega
          have h₂₆ : p ≠ 2 := by
            intro h₂₇
            rw [h₂₇] at h₁
            nlinarith
          have h₂₇ : p = 3 := by
            have h₂₈ : p % 2 = 1 := h₂₅
            have h₂₉ : p ≥ 3 := by omega
            interval_cases p <;> norm_num at h₁ ⊢ <;>
              (try omega) <;>
              (try {
                nlinarith
              }) <;>
              (try {
                simp_all [Nat.Prime]
                <;> omega
              })
          exact h₂₇
        exact h₂₄
      have h₂₂ : p - 1 = 2 := by omega
      have h₂₃ : 2 ^ (p - 1) - 3 = 1 := by
        norm_num [h₂₂]
      rw [h₂₃] at h₅
      norm_num at h₅
  have h₁₄ : n ≠ 0 := by
    intro h₁₅
    rw [h₁₅] at h₁
    norm_num at hp ⊢
    <;> simp_all [Nat.Prime]
  have h₁₅ : n ≥ 1 := by
    by_contra h₁₆
    have h₁₇ : n = 0 := by omega
    contradiction
  have h₁₆ : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 4 := h₁₂
  rcases h₁₆ with (h₁₆ | h₁₆ | h₁₆)
  · -- n % 5 = 0
    have h₁₇ : 5 ∣ n := by
      omega
    obtain ⟨k, hk⟩ := h₁₇
    subst n
    have h₁₈ : p = 2 * (5 * k) ^ 2 + 1 := by rw [hk]
    have h₁₉ : p - 1 = 2 * (5 * k) ^ 2 := by omega
    have h₂₀ : 2 ^ (p - 1) - 3 = 2 ^ (2 * (5 * k) ^ 2) - 3 := by rw [h₁₉]
    rw [h₂₀] at h₅
    have h₂₁ : 11 ∣ 2 ^ (2 * (5 * k) ^ 2) - 3 := by
      have h₂₂ : 2 ^ (2 * (5 * k) ^ 2) % 11 = 1 := by
        have h₂₃ : 2 ^ (2 * (5 * k) ^ 2) % 11 = 1 := by
          have h₂₄ : 2 ^ 10 % 11 = 1 := by norm_num
          have h₂₅ : 10 ∣ 2 * (5 * k) ^ 2 := by
            use 5 * k ^ 2
            ring_nf
            <;> omega
          obtain ⟨m, hm⟩ := h₂₅
          calc
            2 ^ (2 * (5 * k) ^ 2) % 11 = 2 ^ (10 * m) % 11 := by rw [hm]
            _ = (2 ^ 10) ^ m % 11 := by
              rw [← pow_mul]
              <;> simp [pow_mul]
              <;> ring_nf
            _ = 1 ^ m % 11 := by
              rw [h₂₄]
              <;> simp
            _ = 1 := by
              simp [pow_one]
              <;> norm_num
        exact h₂₃
      have h₂₆ : 2 ^ (2 * (5 * k) ^ 2) - 3 ≥ 0 := by
        have h₂₇ : 2 ^ (2 * (5 * k) ^ 2) ≥ 3 := by
          have h₂₈ : 2 * (5 * k) ^ 2 ≥ 2 := by
            have h₂₉ : k ≥ 1 := by
              by_contra h₃₀
              have h₃₁ : k = 0 := by omega
              rw [h₃₁] at hk
              norm_num at hk ⊢
              <;> omega
            nlinarith
          have h₃₀ : 2 ^ (2 * (5 * k) ^ 2) ≥ 2 ^ 2 := by
            exact Nat.pow_le_pow_right (by norm_num) h₂₈
          norm_num at h₃₀ ⊢
          <;> omega
        omega
      have h₂₇ : 2 ^ (2 * (5 * k) ^ 2) % 11 = 1 := h₂₂
      have h₂₈ : (2 ^ (2 * (5 * k) ^ 2) - 3) % 11 = 9 := by
        have h₂₉ : 2 ^ (2 * (5 * k) ^ 2) % 11 = 1 := h₂₂
        have h₃₀ : 2 ^ (2 * (5 * k) ^ 2) ≥ 3 := by
          have h₃₁ : 2 * (5 * k) ^ 2 ≥ 2 := by
            have h₃₂ : k ≥ 1 := by
              by_contra h₃₃
              have h₃₄ : k = 0 := by omega
              rw [h₃₄] at hk
              norm_num at hk ⊢
              <;> omega
            nlinarith
          have h₃₃ : 2 ^ (2 * (5 * k) ^ 2) ≥ 2 ^ 2 := by
            exact Nat.pow_le_pow_right (by norm_num) h₃₁
          norm_num at h₃₃ ⊢
          <;> omega
        have h₃₁ : (2 ^ (2 * (5 * k) ^ 2) - 3) % 11 = (1 - 3) % 11 := by
          have h₃₂ : 2 ^ (2 * (5 * k) ^ 2) % 11 = 1 := h₂₂
          have h₃₃ : (2 ^ (2 * (5 * k) ^ 2) - 3) % 11 = (1 - 3) % 11 := by
            have h₃₄ : 2 ^ (2 * (5 * k) ^ 2) % 11 = 1 := h₂₂
            have h₃₅ : 2 ^ (2 * (5 * k) ^ 2) ≥ 3 := h₃₀
            omega
          exact h₃₃
        norm_num at h₃₁ ⊢
        <;> omega
      have h₂₉ : 11 ∣ 2 ^ (2 * (5 * k) ^ 2) - 3 := by
        omega
      exact h₂₉
    have h₂₂ : 11 < 2 ^ (2 * (5 * k) ^ 2) - 3 := by
      have h₂₃ : 2 * (5 * k) ^ 2 ≥ 2 := by
        have h₂₄ : k ≥ 1 := by
          by_contra h₂₅
          have h₂₆ : k = 0 := by omega
          rw [h₂₆] at hk
          norm_num at hk ⊢
          <;> omega
        nlinarith
      have h₂₄ : 2 ^ (2 * (5 * k) ^ 2) ≥ 2 ^ 2 := by
        exact Nat.pow_le_pow_right (by norm_num) h₂₃
      norm_num at h₂₄ ⊢
      <;> omega
    have h₂₃ : ¬(2 ^ (2 * (5 * k) ^ 2) - 3).Prime := by
      intro h₂₄
      have h₂₅ : 11 ∣ 2 ^ (2 * (5 * k) ^ 2) - 3 := h₂₁
      have h₂₆ : 11 < 2 ^ (2 * (5 * k) ^ 2) - 3 := h₂₂
      have h₂₇ : ¬(2 ^ (2 * (5 * k) ^ 2) - 3).Prime := by
        exact Nat.Prime.not_dvd_of_lt h₂₄ h₂₆ h₂₅
      exact h₂₇
    exact h₂₃ h₅
  · -- n % 5 = 1
    have h₁₇ : n % 5 = 1 := h₁₆
    have h₁₈ : n % 2 = 1 := by
      by_contra h₁₉
      have h₂₀ : 2 ∣ n := by omega
      obtain ⟨k, hk⟩ := h₂₀
      subst n
      have h₂₁ : (2 * k) % 5 = 1 := h₁₇
      have h₂₂ : k % 5 = 3 := by
        have h₂₃ : (2 * k) % 5 = 1 := h₂₁
        have h₂₄ : k % 5 = 3 := by
          have h₂₅ : k % 5 < 5 := Nat.mod_lt k (by norm_num)
          interval_cases k % 5 <;> norm_num at h₂₃ ⊢ <;> omega
        exact h₂₄
      have h₂₃ : n % 3 = 0 := h₁₃
      have h₂₄ : (2 * k) % 3 = 0 := by
        omega
      have h₂₅ : k % 3 = 0 := by
        have h₂₆ : (2 * k) % 3 = 0 := h₂₄
        have h₂₇ : k % 3 = 0 := by
          have h₂₈ : k % 3 < 3 := Nat.mod_lt k (by norm_num)
          interval_cases k % 3 <;> norm_num at h₂₆ ⊢ <;> omega
        exact h₂₇
      have h₂₆ : k % 15 = 3 := by
        have h₂₇ : k % 5 = 3 := h₂₂
        have h₂₈ : k % 3 = 0 := h₂₅
        have h₂₉ : k % 15 = 3 := by
          have h₃₀ : k % 15 < 15 := Nat.mod_lt k (by norm_num)
          interval_cases k % 15 <;> norm_num at h₂₇ h₂₈ ⊢ <;> omega
        exact h₂₉
      have h₃₀ : 2 * (2 * k) ^ 2 % 10 = 8 := by
        have h₃₁ : k % 15 = 3 := h₂₆
        have h₃₂ : k % 5 = 3 := by omega
        have h₃₃ : k % 2 = 0 := by
          omega
        have h₃₄ : k % 10 = 8 := by
          have h₃₅ : k % 10 < 10 := Nat.mod_lt k (by norm_num)
          interval_cases k % 10 <;> norm_num at h₃₂ h₃₃ ⊢ <;> omega
        have h₃₆ : 2 * (2 * k) ^ 2 % 10 = 8 := by
          have h₃₇ : k % 10 = 8 := h₃₄
          have h₃₈ : (2 * k) ^ 2 % 5 = 4 := by
            have h₃₉ : (2 * k) % 5 = 1 := by omega
            have h₄₀ : (2 * k) ^ 2 % 5 = 1 := by
              norm_num [pow_two, Nat.mul_mod, Nat.add_mod, Nat.mod_mod]
              <;> omega
            omega
          have h₄₁ : 2 * (2 * k) ^ 2 % 10 = 8 := by
            have h₄₂ : (2 * k) ^ 2 % 5 = 4 := h₃₈
            have h₄₃ : (2 * k) ^ 2 % 2 = 0 := by
              have h₄₄ : 2 ∣ (2 * k) := by
                use k
                <;> ring
              have h₄₅ : 2 ∣ (2 * k) ^ 2 := by
                exact dvd_pow h₄₄ (by norm_num)
              omega
            omega
          exact h₄₁
        exact h₃₆
      have h₃₁ : 2 ^ (2 * (2 * k) ^ 2) % 11 = 4 := by
        have h₃₂ : 2 ^ 10 % 11 = 1 := by norm_num
        have h₃₃ : 2 * (2 * k) ^ 2 % 10 = 8 := h₃₀
        have h₃₄ : 2 ^ (2 * (2 * k) ^ 2) % 11 = 4 := by
          have h₃₅ : 2 * (2 * k) ^ 2 = 10 * ((2 * (2 * k) ^ 2) / 10) + 8 := by
            omega
          rw [h₃₅]
          have h₃₆ : 2 ^ (10 * ((2 * (2 * k) ^ 2) / 10) + 8) % 11 = 4 := by
            calc
              2 ^ (10 * ((2 * (2 * k) ^ 2) / 10) + 8) % 11 = ((2 ^ 10) ^ ((2 * (2 * k) ^ 2) / 10) * 2 ^ 8) % 11 := by
                rw [pow_add, pow_mul]
                <;> ring_nf
              _ = (1 ^ ((2 * (2 * k) ^ 2) / 10) * 2 ^ 8) % 11 := by
                rw [h₃₂]
                <;> simp [pow_one]
              _ = 2 ^ 8 % 11 := by
                simp [pow_one, Nat.mul_mod]
                <;> norm_num
              _ = 4 := by norm_num
          exact h₃₆
        exact h₃₄
      have h₃₂ : (2 ^ (2 * (2 * k) ^ 2) - 3) % 11 = 1 := by
        have h₃₃ : 2 ^ (2 * (2 * k) ^ 2) % 11 = 4 := h₃₁
        have h₃₄ : 2 ^ (2 * (2 * k) ^ 2) ≥ 3 := by
          have h₃₅ : 2 * (2 * k) ^ 2 ≥ 2 := by
            have h₃₆ : k ≥ 1 := by
              by_contra h₃₇
              have h₃₈ : k = 0 := by omega
              rw [h₃₈] at h₁₇
              norm_num at h₁₇ ⊢
              <;> omega
            nlinarith
          have h₃₇ : 2 ^ (2 * (2 * k) ^ 2) ≥ 2 ^ 2 := by
            exact Nat.pow_le_pow_right (by norm_num) h₃₅
          norm_num at h₃₇ ⊢
          <;> omega
        have h₃₅ : (2 ^ (2 * (2 * k) ^ 2) - 3) % 11 = (4 - 3) % 11 := by
          have h₃₆ : 2 ^ (2 * (2 * k) ^ 2) % 11 =
