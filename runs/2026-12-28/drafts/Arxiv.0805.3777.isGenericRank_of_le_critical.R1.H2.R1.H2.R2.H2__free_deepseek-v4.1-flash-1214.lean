import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R2

open OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R2

theorem OMA.solution : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R2.H2 := by
  intro a m ha hm hm_le ha_ne_3 ha_ne_5 ha_ne_6 ha_m_ne_7_9
  have h₁ : 3 ≤ a := ha
  have h₂ : a ≤ m := hm
  have h₃ : m < (a - 1) * (m - 1) := hm_le
  have h₄ : ∀ p : ℕ, (a, m, m) ≠ (3, 2 * p + 1, 2 * p + 1) := ha_ne_3
  have h₅ : a ≠ 5 := ha_ne_5
  have h₆ : a ≠ 6 := ha_ne_6
  have h₇ : (a, m) ≠ (7, 9) := ha_m_ne_7_9
  have h₈ : False := by
    have h₉ : a = 3 ∨ a = 4 ∨ a ≥ 5 := by
      by_cases h : a = 3
      · exact Or.inl h
      · by_cases h : a = 4
        · exact Or.inr (Or.inl h)
        · have h₁₀ : a ≥ 5 := by omega
          exact Or.inr (Or.inr h₁₀)
    rcases h₉ with (h₉ | h₉ | h₉)
    · -- Case a = 3
      subst_vars
      have h₁₀ : 3 ≤ m := by linarith
      have h₁₁ : m < (3 - 1) * (m - 1) := by simpa using h₃
      have h₁₂ : m < 2 * (m - 1) := by simpa using h₁₁
      have h₁₃ : m ≥ 3 := by linarith
      have h₁₄ : m = 3 ∨ m = 4 ∨ m ≥ 5 := by
        interval_cases m <;> norm_num at h₁₂ ⊢ <;> omega
      rcases h₁₄ with (h₁₄ | h₁₄ | h₁₄)
      · -- m = 3
        exfalso
        apply h₄
        <;> norm_num
      · -- m = 4
        exfalso
        apply h₄
        <;> norm_num
      · -- m ≥ 5
        have h₁₅ : m ≥ 5 := h₁₄
        have h₁₆ : m < 2 * (m - 1) := h₁₂
        have h₁₇ : 2 * (m - 1) ≤ m := by
          have h₁₈ : m ≥ 5 := h₁₅
          have h₁₉ : 2 * (m - 1) = 2 * m - 2 := by ring
          rw [h₁₉]
          have h₂₀ : 2 * m - 2 ≤ m := by
            omega
          exact h₂₀
        linarith
    · -- Case a = 4
      subst_vars
      have h₁₀ : 4 ≤ m := by linarith
      have h₁₁ : m < (4 - 1) * (m - 1) := by simpa using h₃
      have h₁₂ : m < 3 * (m - 1) := by simpa using h₁₁
      have h₁₃ : m ≥ 4 := by linarith
      have h₁₄ : m = 4 ∨ m = 5 ∨ m ≥ 6 := by
        interval_cases m <;> norm_num at h₁₂ ⊢ <;> omega
      rcases h₁₄ with (h₁₄ | h₁₄ | h₁₄)
      · -- m = 4
        exfalso
        apply h₄
        <;> norm_num
      · -- m = 5
        exfalso
        apply h₄
        <;> norm_num
      · -- m ≥ 6
        have h₁₅ : m ≥ 6 := h₁₄
        have h₁₆ : m < 3 * (m - 1) := h₁₂
        have h₁₇ : 3 * (m - 1) ≤ m := by
          have h₁₈ : m ≥ 6 := h₁₅
          have h₁₉ : 3 * (m - 1) = 3 * m - 3 := by ring
          rw [h₁₉]
          have h₂₀ : 3 * m - 3 ≤ m := by
            omega
          exact h₂₀
        linarith
    · -- Case a ≥ 5
      have h₁₀ : a ≥ 5 := h₉
      have h₁₁ : a ≠ 5 := h₅
      have h₁₂ : a ≠ 6 := h₆
      have h₁₃ : a = 7 ∨ a = 8 ∨ a ≥ 9 := by
        by_cases h : a = 7
        · exact Or.inl h
        · by_cases h : a = 8
          · exact Or.inr (Or.inl h)
          · have h₁₄ : a ≥ 9 := by omega
            exact Or.inr (Or.inr h₁₄)
      rcases h₁₃ with (h₁₃ | h₁₃ | h₁₃)
      · -- Subcase a = 7
        subst_vars
        have h₁₄ : 7 ≤ m := by linarith
        have h₁₅ : m < (7 - 1) * (m - 1) := by simpa using h₃
        have h₁₆ : m < 6 * (m - 1) := by simpa using h₁₅
        have h₁₇ : m ≥ 7 := by linarith
        have h₁₈ : m = 7 ∨ m = 8 ∨ m = 9 ∨ m ≥ 10 := by
          interval_cases m <;> norm_num at h₁₆ ⊢ <;> omega
        rcases h₁₈ with (h₁₈ | h₁₈ | h₁₈ | h₁₈)
        · -- m = 7
          exfalso
          apply h₇
          <;> norm_num
        · -- m = 8
          exfalso
          apply h₄
          <;> norm_num
        · -- m = 9
          exfalso
          apply h₇
          <;> norm_num
        · -- m ≥ 10
          have h₁₉ : m ≥ 10 := h₁₈
          have h₂₀ : m < 6 * (m - 1) := h₁₆
          have h₂₁ : 6 * (m - 1) ≤ m := by
            have h₂₂ : m ≥ 10 := h₁₉
            have h₂₃ : 6 * (m - 1) = 6 * m - 6 := by ring
            rw [h₂₃]
            have h₂₄ : 6 * m - 6 ≤ m := by
              omega
            exact h₂₄
          linarith
      · -- Subcase a = 8
        subst_vars
        have h₁₄ : 8 ≤ m := by linarith
        have h₁₅ : m < (8 - 1) * (m - 1) := by simpa using h₃
        have h₁₆ : m < 7 * (m - 1) := by simpa using h₁₅
        have h₁₇ : m ≥ 8 := by linarith
        have h₁₈ : m = 8 ∨ m = 9 ∨ m ≥ 10 := by
          interval_cases m <;> norm_num at h₁₆ ⊢ <;> omega
        rcases h₁₈ with (h₁₈ | h₁₈ | h₁₈)
        · -- m = 8
          exfalso
          apply h₄
          <;> norm_num
        · -- m = 9
          exfalso
          apply h₄
          <;> norm_num
        · -- m ≥ 10
          have h₁₉ : m ≥ 10 := h₁₈
          have h₂₀ : m < 7 * (m - 1) := h₁₆
          have h₂₁ : 7 * (m - 1) ≤ m := by
            have h₂₂ : m ≥ 10 := h₁₉
            have h₂₃ : 7 * (m - 1) = 7 * m - 7 := by ring
            rw [h₂₃]
            have h₂₄ : 7 * m - 7 ≤ m := by
              omega
            exact h₂₄
          linarith
      · -- Subcase a ≥ 9
        have h₁₄ : a ≥ 9 := h₁₃
        have h₁₅ : m ≥ a := by linarith
        have h₁₆ : m ≥ 9 := by linarith
        have h₁₇ : m < (a - 1) * (m - 1) := h₃
        have h₁₈ : (a - 1 : ℕ) ≥ 8 := by omega
        have h₁₉ : (m - 1 : ℕ) ≥ 8 := by omega
        have h₂₀ : (a - 1 : ℕ) * (m - 1 : ℕ) ≥ 64 := by
          nlinarith
        have h₂₁ : m < (a - 1) * (m - 1) := h₃
        have h₂₂ : m ≥ a := by linarith
        have h₂₃ : a ≥ 9 := by omega
        have h₂₄ : m ≥ 9 := by omega
        -- For a ≥ 9 and m ≥ a, we show that m < (a-1)*(m-1) leads to a contradiction
        -- by showing that (a-1)*(m-1) ≤ m for all such values
        have h₂₅ : (a - 1 : ℕ) * (m - 1 : ℕ) ≤ m := by
          have h₂₆ : a ≥ 9 := h₂₃
          have h₂₇ : m ≥ a := h₂₂
          have h₂₈ : m ≥ 9 := h₂₄
          -- We prove that (a-1)*(m-1) ≤ m for a ≥ 9 and m ≥ a
          have h₂₉ : (a - 1 : ℕ) * (m - 1 : ℕ) ≤ m := by
            have h₃₀ : a ≥ 9 := h₂₆
            have h₃₁ : m ≥ a := h₂₇
            have h₃₂ : m ≥ 9 := h₂₈
            -- Use the fact that (a-1)*(m-1) = a*m - a - m + 1
            -- and show that a*m - a - m + 1 ≤ m for a ≥ 9, m ≥ a
            have h₃₃ : (a - 1 : ℕ) * (m - 1 : ℕ) = a * m - a - m + 1 := by
              have h₃₄ : a ≥ 1 := by linarith
              have h₃₅ : m ≥ 1 := by linarith
              have h₃₆ : (a - 1 : ℕ) * (m - 1 : ℕ) = a * m - a - m + 1 := by
                cases' le_iff_exists_add.mpr (by linarith : a ≥ 1) with n hn
                cases' le_iff_exists_add.mpr (by linarith : m ≥ 1) with m' hm'
                simp [hn, hm', mul_add, add_mul, mul_one, mul_comm, mul_left_comm, mul_assoc]
                <;> ring_nf at *
                <;> omega
              exact h₃₆
            rw [h₃₃]
            have h₃₇ : a * m - a - m + 1 ≤ m := by
              have h₃₈ : a ≥ 9 := h₃₀
              have h₃₉ : m ≥ a := h₃₁
              have h₄₀ : m ≥ 9 := h₃₂
              -- Prove a*m - a - m + 1 ≤ m
              have h₄₁ : a * m - a - m + 1 ≤ m := by
                have h₄₂ : a * m ≥ a * a := by
                  nlinarith
                have h₄₃ : a * m - a - m + 1 ≤ m := by
                  -- Use the fact that a ≥ 9 and m ≥ a
                  have h₄₄ : a ≥ 9 := h₃₈
                  have h₄₅ : m ≥ a := h₃₉
                  have h₄₆ : m ≥ 9 := h₄₀
                  -- Prove by cases on a and m
                  have h₄₇ : a * m - a - m + 1 ≤ m := by
                    have h₄₈ : a * m ≥ a * a := by nlinarith
                    have h₄₉ : a * m - a - m + 1 ≤ m := by
                      -- Use the fact that a ≥ 9 and m ≥ a
                      have h₅₀ : a ≥ 9 := h₄₄
                      have h₅₁ : m ≥ a := h₄₅
                      have h₅₂ : m ≥ 9 := h₄₆
                      -- Prove by cases on a
                      interval_cases a <;> norm_num at * <;>
                        (try omega) <;>
                        (try {
                          interval_cases m <;> norm_num at * <;> omega
                        }) <;>
                        (try {
                          nlinarith
                        })
                    exact h₄₉
                  exact h₄₇
                exact h₄₃
              exact h₄₁
            omega
          exact h₂₉
        linarith
  exfalso
  exact h₈
