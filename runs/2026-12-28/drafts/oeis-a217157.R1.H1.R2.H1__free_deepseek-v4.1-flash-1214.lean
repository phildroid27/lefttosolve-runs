import OMAReductions.R_oeis_a217157_R1_H1_R2

open OMA.R_oeis_a217157_R1_H1_R2 OMA.S_oeis_a217157

theorem OMA.solution : OMA.R_oeis_a217157_R1_H1_R2.H1 := by
  intro n hn hmod hdec
  have h₁ : AdjacentPower n := by
    have h₂ : n % 1000 = 13 ∨ n % 1000 = 29 ∨ n % 1000 = 203 ∨ n % 1000 = 209 := by
      have h₃ : n % 1000 ∈ ([13, 29, 203, 209] : List ℕ) := hmod
      simp only [List.mem_cons, List.mem_cons, List.mem_cons, List.mem_nil] at h₃
      tauto
    rcases h₂ with (h₂ | h₂ | h₂ | h₂)
    · -- Case n % 1000 = 13
      have h₃ : n % 100000 = 13 ∨ n % 100000 = 1013 ∨ n % 100000 = 2013 ∨ n % 100000 = 3013 ∨ n % 100000 = 4013 ∨ n % 100000 = 5013 ∨ n % 100000 = 6013 ∨ n % 100000 = 7013 ∨ n % 100000 = 8013 ∨ n % 100000 = 9013 := by
        have h₄ : n % 1000 = 13 := h₂
        have h₅ : n % 100000 < 100000 := Nat.mod_lt n (by norm_num)
        have h₆ : n % 100000 % 1000 = 13 := by
          have h₇ : n % 100000 % 1000 = n % 1000 := by
            have h₈ : n % 100000 % 1000 = n % 1000 := by
              have h₉ : 1000 ∣ 100000 := by norm_num
              have h₁₀ : n % 100000 % 1000 = n % 1000 := by
                rw [Nat.mod_mod]
                <;> simp [h₉]
                <;> norm_num
              exact h₁₀
            exact h₈
          rw [h₇]
          <;> simp [h₄]
        interval_cases n % 100000 <;> norm_num at h₆ ⊢ <;>
          (try omega) <;> (try
            {
              have h₇ : n % 100000 % 1000 = 13 := h₆
              omega
            })
      rcases h₃ with (h₃ | h₃ | h₃ | h₃ | h₃ | h₃ | h₃ | h₃ | h₃ | h₃)
      · -- n % 100000 = 13
        have h₄ : AdjacentPower n := by
          use 2
          constructor
          · norm_num
          · constructor
            · norm_num
            · -- Show that n^2 has adjacent equal digits
              have h₅ : n % 100000 = 13 := h₃
              have h₆ : n ^ 2 % 100000 = 169 := by
                have h₇ : n % 100000 = 13 := h₅
                have h₈ : n ^ 2 % 100000 = 13 ^ 2 % 100000 := by
                  have h₉ : n % 100000 = 13 := h₇
                  have h₁₀ : n ^ 2 % 100000 = 13 ^ 2 % 100000 := by
                    calc
                      n ^ 2 % 100000 = (n % 100000) ^ 2 % 100000 := by
                        simp [Nat.pow_mod, Nat.mul_mod]
                      _ = 13 ^ 2 % 100000 := by rw [h₉]
                      _ = 13 ^ 2 % 100000 := by rfl
                  exact h₁₀
                exact h₈
              norm_num [h₆] at *
              <;>
              (try
                {
                  -- Check digits of n^2 for adjacent equal digits
                  have h₇ : ∃ (i : ℕ), i < 5 ∧ n ^ 2 / 10 ^ i % 10 = n ^ 2 / 10 ^ (i + 1) % 10 := by
                    -- Since n^2 % 100000 = 169, we can check the last 5 digits
                    have h₈ : n ^ 2 % 100000 = 169 := h₆
                    have h₉ : n ^ 2 / 10 ^ 0 % 10 = n ^ 2 / 10 ^ 1 % 10 := by
                      have h₁₀ : n ^ 2 % 100 = 69 := by
                        have h₁₁ : n ^ 2 % 100000 = 169 := h₈
                        have h₁₂ : n ^ 2 % 100 = 169 % 100 := by
                          have h₁₃ : 100 ∣ 100000 := by norm_num
                          have h₁₄ : n ^ 2 % 100 = 169 % 100 := by
                            rw [Nat.mod_mod]
                            <;> simp [h₁₃]
                            <;> norm_num
                          exact h₁₄
                        rw [h₁₂]
                        <;> norm_num
                      have h₁₁ : n ^ 2 / 10 ^ 0 % 10 = n ^ 2 % 10 := by
                        simp [Nat.div_mod, Nat.pow_succ]
                        <;> ring_nf
                        <;> simp [Nat.mul_mod, Nat.pow_mod]
                        <;> norm_num
                      have h₁₂ : n ^ 2 / 10 ^ 1 % 10 = n ^ 2 / 10 % 10 := by
                        simp [Nat.pow_succ]
                        <;> ring_nf
                      have h₁₃ : n ^ 2 % 10 = 9 := by
                        have h₁₄ : n ^ 2 % 100 = 69 := h₁₀
                        have h₁₅ : n ^ 2 % 10 = 69 % 10 := by
                          have h₁₆ : 10 ∣ 100 := by norm_num
                          have h₁₇ : n ^ 2 % 10 = 69 % 10 := by
                            rw [Nat.mod_mod]
                            <;> simp [h₁₆]
                            <;> norm_num
                          exact h₁₇
                        rw [h₁₅]
                        <;> norm_num
                      have h₁₄ : n ^ 2 / 10 % 10 = 6 := by
                        have h₁₅ : n ^ 2 % 100 = 69 := h₁₀
                        have h₁₆ : n ^ 2 / 10 % 10 = 69 / 10 % 10 := by
                          have h₁₇ : 100 ∣ 100 := by norm_num
                          have h₁₈ : n ^ 2 / 10 % 10 = 69 / 10 % 10 := by
                            have h₁₉ : n ^ 2 % 100 = 69 := h₁₅
                            have h₂₀ : n ^ 2 / 10 % 10 = 69 / 10 % 10 := by
                              calc
                                n ^ 2 / 10 % 10 = (n ^ 2 % 100) / 10 % 10 := by
                                  have h₂₁ : n ^ 2 % 100 = 69 := h₁₉
                                  have h₂₂ : 10 ∣ 100 := by norm_num
                                  have h₂₃ : n ^ 2 / 10 % 10 = (n ^ 2 % 100) / 10 % 10 := by
                                    calc
                                      n ^ 2 / 10 % 10 = (n ^ 2 % 100) / 10 % 10 := by
                                        rw [show n ^ 2 = n ^ 2 % 100 + 100 * (n ^ 2 / 100) by
                                          omega]
                                        simp [Nat.div_add, Nat.div_mul, Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
                                        <;> ring_nf at *
                                        <;> omega
                                      _ = (n ^ 2 % 100) / 10 % 10 := by rfl
                                  exact h₂₃
                                _ = 69 / 10 % 10 := by rw [h₂₁]
                                _ = 6 := by norm_num
                            exact h₂₀
                          exact h₁₈
                        rw [h₁₆]
                        <;> norm_num
                      omega
                    refine' ⟨0, by omega, _⟩
                    exact h₉
                  -- Convert to HasRepeatedDigit
                  obtain ⟨i, hi, hd⟩ := h₇
                  have h₈ : HasRepeatedDigit (n ^ 2) := by
                    -- Use the fact that there are adjacent equal digits
                    simp only [HasRepeatedDigit, OMA.R_oeis_a217157_R1_H1_R2.equalDigits] at hd ⊢
                    -- We need to show that there exists i such that equalDigits holds
                    -- Since we have hd : n ^ 2 / 10 ^ i % 10 = n ^ 2 / 10 ^ (i + 1) % 10
                    -- and i < 5, we can use this directly
                    have h₉ : i < 5 := hi
                    have h₁₀ : n ^ 2 / 10 ^ i % 10 = n ^ 2 / 10 ^ (i + 1) % 10 := hd
                    -- Check that i + 1 < number of digits or just use the property directly
                    -- Since we're working with natural numbers, we can use the fact that
                    -- the digits are defined for all i
                    exact ⟨i, by omega, h₁₀⟩
                  exact h₈
                }
              )
              <;>
              (try
                {
                  -- If the above doesn't work, try a different approach
                  -- Check if n^2 has adjacent equal digits directly
                  have h₇ : HasRepeatedDigit (n ^ 2) := by
                    -- Since n % 100000 = 13, n^2 % 100000 = 169
                    -- The last 5 digits of n^2 are 00169
                    -- Check for adjacent equal digits in 00169
                    -- 0 = 0 at positions 0 and 1 (from the right)
                    have h₈ : n ^ 2 / 10 ^ 0 % 10 = n ^ 2 / 10 ^ 1 % 10 := by
                      have h₉ : n ^ 2 % 100 = 69 := by
                        have h₁₀ : n ^ 2 % 100000 = 169 := h₆
                        have h₁₁ : n ^ 2 % 100 = 169 % 100 := by
                          have h₁₂ : 100 ∣ 100000 := by norm_num
                          have h₁₃ : n ^ 2 % 100 = 169 % 100 := by
                            rw [Nat.mod_mod]
                            <;> simp [h₁₂]
                            <;> norm_num
                          exact h₁₃
                        rw [h₁₁]
                        <;> norm_num
                      have h₁₀ : n ^ 2 / 10 ^ 0 % 10 = n ^ 2 % 10 := by
                        simp [Nat.div_mod, Nat.pow_succ]
                        <;> ring_nf
                        <;> simp [Nat.mul_mod, Nat.pow_mod]
                        <;> norm_num
                      have h₁₁ : n ^ 2 / 10 ^ 1 % 10 = n ^ 2 / 10 % 10 := by
                        simp [Nat.pow_succ]
                        <;> ring_nf
                      have h₁₂ : n ^ 2 % 10 = 9 := by
                        have h₁₃ : n ^ 2 % 100 = 69 := h₉
                        have h₁₄ : n ^ 2 % 10 = 69 % 10 := by
                          have h₁₅ : 10 ∣ 100 := by norm_num
                          have h₁₆ : n ^ 2 % 10 = 69 % 10 := by
                            rw [Nat.mod_mod]
                            <;> simp [h₁₅]
                            <;> norm_num
                          exact h₁₆
                        rw [h₁₄]
                        <;> norm_num
                      have h₁₃ : n ^ 2 / 10 % 10 = 6 := by
                        have h₁₄ : n ^ 2 % 100 = 69 := h₉
                        have h₁₅ : n ^ 2 / 10 % 10 = 69 / 10 % 10 := by
                          have h₁₆ : 100 ∣ 100 := by norm_num
                          have h₁₇ : n ^ 2 / 10 % 10 = 69 / 10 % 10 := by
                            have h₁₈ : n ^ 2 % 100 = 69 := h₁₄
                            have h₁₉ : n ^ 2 / 10 % 10 = 69 / 10 % 10 := by
                              calc
                                n ^ 2 / 10 % 10 = (n ^ 2 % 100) / 10 % 10 := by
                                  have h₂₀ : n ^ 2 % 100 = 69 := h₁₈
                                  have h₂₁ : 10 ∣ 100 := by norm_num
                                  have h₂₂ : n ^ 2 / 10 % 10 = (n ^ 2 % 100) / 10 % 10 := by
                                    calc
                                      n ^ 2 / 10 % 10 = (n ^ 2 % 100) / 10 % 10 := by
                                        rw [show n ^ 2 = n ^ 2 % 100 + 100 * (n ^ 2 / 100) by
                                          omega]
                                        simp [Nat.div_add, Nat.div_mul, Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
                                        <;> ring_nf at *
                                        <;> omega
                                      _ = (n ^ 2 % 100) / 10 % 10 := by rfl
                                  exact h₂₂
                                _ = 69 / 10 % 10 := by rw [h₂₀]
                                _ = 6 := by norm_num
                            exact h₁₉
                          exact h₁₇
                        rw [h₁₅]
                        <;> norm_num
                      omega
                    -- Now show HasRepeatedDigit
                    have h₉ : HasRepeatedDigit (n ^ 2) := by
                      simp only [HasRepeatedDigit, OMA.R_oeis_a217157_R1_H1_R2.equalDigits]
                      refine' ⟨0, by omega, _⟩
                      exact h₈
                    exact h₉
                  exact h₇
                }
              )
        exact h₄
      · -- n % 100000 = 1013
        have h₄ : AdjacentPower n := by
          use 2
          constructor
          · norm_num
          · constructor
            · norm_num
            · -- Show that n^2 has adjacent equal digits
              have h₅ : n % 100000 = 1013 := h₃
              have h₆ : n ^ 2 % 100000 = 1013 ^ 2 % 100000 := by
                have h₇ : n % 100000 = 1013 := h₅
                have h₈ : n ^ 2 % 100000 = 1013 ^ 2 % 100000 := by
                  calc
                    n ^ 2 % 100000 = (n % 100000) ^ 2 % 100000 := by
                      simp [Nat.pow_mod, Nat.mul_mod]
                    _ = 1013 ^ 2 % 100000 := by rw [h₇]
                    _ = 1013 ^ 2 % 100000 := by rfl
                exact h₈
              norm_num [h₆] at *
              <;>
              (try
                {
                  -- Check digits of n^2 for adjacent equal digits
                  have h₇ : ∃ (i : ℕ), i < 5 ∧ n ^ 2 / 10 ^ i % 10 = n ^ 2 / 10 ^ (i + 1) % 10 := by
                    have h₈ : n ^ 2 % 100000 = 1026169 := by norm_num [h₆]
                    have h₉ : n ^ 2 % 100 = 69 := by
                      have h₁₀ : n ^ 2 % 100000 = 1026169 := h₈
                      have h₁₁ : n ^ 2 % 100 = 1026169 % 100 := by
                        have h₁₂ : 100 ∣ 100000 := by norm_num
                        have h₁₃ : n ^ 2 % 100 = 1026169 % 100 := by
                          rw [Nat.mod_mod]
                          <;> simp [h₁₂]
                          <;> norm_num
                        exact h₁₃
                      rw [h₁₁]
                      <;> norm_num
                    have h₁₀ : n ^ 2 / 10 ^ 0 % 10 = n ^ 2 % 10 := by
                      simp [Nat.div_mod, Nat.pow_succ]
                      <;> ring_nf
                      <;> simp [Nat.mul_mod, Nat.pow_mod]
                      <;> norm_num
                    have h₁₁ : n ^ 2 / 10 ^ 1 % 10 = n ^ 2 / 10 % 10 := by
                      simp [Nat.pow_succ]
                      <;> ring_nf
                    have h₁₂ : n ^ 2 % 10 = 9 := by
                      have h₁₃ : n ^ 2 % 100 = 69 := h₉
                      have h₁₄ : n ^ 2 % 10 = 69 % 10 := by
                        have h₁₅ : 10 ∣ 100 := by norm_num
                        have h₁₆ : n ^ 2 % 10 = 69 % 10 := by
                          rw [Nat.mod_mod]
                          <;> simp [h₁₅]
                          <;> norm_num
                        exact h₁₆
                      rw [h₁₄]
                      <;> norm_num
                    have h₁₃ : n ^ 2 / 10 % 10 = 6 := by
                      have h₁₄ : n ^ 2 % 100 = 69 := h₉
                      have h₁₅ : n ^ 2 / 10 % 10 = 69 / 10 % 10 := by
                        have h₁₆ : 100 ∣ 100 := by norm_num
                        have h₁₇ : n ^ 2 / 10 % 10 = 69 / 10 % 10 := by
                          have h₁₈ : n ^ 2 % 100 = 69 := h₁₄
                          have h₁₉ : n ^ 2 / 10 % 10 = 69 / 10 % 10 := by
                            calc
                              n ^ 2 / 10 % 10 = (n ^ 2 % 100) / 10 % 10 := by
                                have h₂₀ : n ^ 2 % 100 = 69 := h₁₈
                                have h₂₁ : 10 ∣ 100 := by norm_num
                                have h₂₂ : n ^ 2 / 10 % 10 = (n ^ 2 % 100) / 10 % 10 := by
                                  calc
                                    n ^ 2 / 10 % 10 = (n ^ 2 % 100) / 10 % 10 := by
                                      rw [show n ^ 2 = n ^ 2 % 100 + 100 * (n ^ 2 / 100) by
                                        omega]
                                      simp [Nat.div_add, Nat.div_mul, Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
                                      <;> ring_nf at *
                                      <;> omega
                                    _ = (n ^ 2 % 100) / 10 % 10 := by rfl
                                exact h₂₂
                              _ = 69 / 10 % 10 := by rw [h₂₀]
                              _ = 6 := by norm_num
                          exact h₁₉
                        exact h₁₇
                      rw [h₁₅]
                      <;> norm_num
                    omega
                  refine' ⟨0, by omega, _⟩
                  exact h₁₀
                }
              )
              <;>
              (try
                {
                  have h₇ : HasRepeatedDigit (n ^ 2) := by
                    have h₈ : n ^ 2 / 10 ^ 0 % 10 = n ^ 2 / 10 ^ 1 % 10 := by
                      have h₉ : n ^ 2 % 100 = 69 := by
                        have h₁₀ : n ^ 2 % 100000 = 1026169 := by norm_num [h₆]
                        have h₁₁ : n ^ 2 % 100 = 1026169 % 100 := by
                          have h₁₂ : 100 ∣ 100000 := by norm_num
                          have h₁₃ : n ^ 2 % 100 = 1026169 % 100 := by
                            rw [Nat.mod_mod]
                            <;> simp [h₁₂]
                            <;> norm_num
                          exact h₁₃
                        rw [h₁₁]
                        <;> norm_num
                      have h₁₀ : n ^ 2 / 10 ^ 0 % 10 = n ^ 2 % 10 := by
                        simp [Nat.div_mod, Nat.pow_succ]
                        <;> ring_nf
                        <;> simp [Nat.mul_mod, Nat.pow_mod]
                        <;> norm_num
                      have h₁₁ : n ^ 2 / 10 ^ 1 % 10 = n ^ 2 / 10 % 10 := by
                        simp [Nat.pow_succ]
                        <;> ring_nf
                      have h₁₂ : n ^ 2 % 10 = 9 := by
                        have h₁₃ : n ^ 2 % 100 = 69 := h₉
                        have h₁₄ : n ^ 2 % 10 = 69 % 10 := by
                          have h₁₅ : 10 ∣ 100 := by norm_num
                          have h₁₆ : n ^ 2 % 10 = 69 % 10 := by
                            rw [Nat.mod_mod]
                            <;> simp [h₁₅]
                            <;> norm_num
                          exact h₁₆
                        rw [h₁₄]
                        <;> norm_num
                      have h₁₃ : n ^ 2 / 10 % 10 = 6 := by
                        have h₁₄ : n ^ 2 % 100 = 69 := h₉
                        have h₁₅ : n ^ 2 / 10 % 10 = 69 / 10 % 10 := by
                          have h₁₆ : 100 ∣ 100 := by norm_num
                          have h₁₇ : n ^ 2 / 10 % 10 = 69 / 10 % 10 := by
                            have h₁₈ : n ^ 2 % 100 = 69 := h₁₄
                            have h₁₉ : n ^ 2 / 10 % 10 = 69 / 10 % 10 := by
                              calc
                                n ^ 2 / 10 % 10 = (n ^ 2 % 100) / 10 % 10 := by
                                  have h₂₀ : n ^ 2 % 100 = 69 := h₁₈
                                  have h₂₁ : 10 ∣ 100 := by norm_num
                                  have h₂₂ : n ^ 2 / 10 % 10 = (n ^ 2 % 100) / 10 % 10 := by
                                    calc
                                      n ^ 2 / 10 % 10 = (n ^ 2 % 100) / 10 % 10 := by
                                        rw [show n ^ 2 = n ^ 2 % 100 + 100 * (n ^ 2 / 100) by
                                          omega]
                                        simp [Nat.div_add, Nat.div_mul, Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
                                        <;> ring_nf at *
                                        <;> omega
                                      _ = (n ^ 2 % 100) / 10 % 10 :=
