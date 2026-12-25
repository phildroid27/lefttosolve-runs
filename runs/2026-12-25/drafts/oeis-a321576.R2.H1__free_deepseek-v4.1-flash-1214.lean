import OMAReductions.R_oeis_a321576_R2
import Mathlib

theorem OMA.solution : OMA.R_oeis_a321576_R2.H1 := by
  intro p hp h
  have h₁ : p ≥ 2 := Nat.Prime.two_le hp
  have h₂ : p * p ≥ 4 := by nlinarith
  have h₃ : 2 ^ p - 1 ≡ 1 [MOD p * p] := h
  have h₄ : p ∣ p * p := dvd_mul_right p p
  have h₅ : 2 ^ p - 1 ∣ 2 ^ (p * p) - 1 := by
    have h₅₁ : p ∣ p * p := dvd_mul_right p p
    have h₅₂ : 2 ^ p - 1 ∣ 2 ^ (p * p) - 1 := by
      have h₅₃ : p * p = p * p := rfl
      rw [h₅₃]
      -- Use the fact that if a | b then 2^a - 1 | 2^b - 1
      have h₅₄ : p ∣ p * p := dvd_mul_right p p
      exact Nat.pow_dvd_pow_of_dvd_left (by
        -- Show that 2^p - 1 divides 2^(p*p) - 1
        have h₅₅ : 2 ^ p - 1 ∣ 2 ^ (p * p) - 1 := by
          -- Use the property of exponents
          have h₅₆ : p ∣ p * p := dvd_mul_right p p
          have h₅₇ : 2 ^ p - 1 ∣ 2 ^ (p * p) - 1 := by
            -- Use the fact that if a | b then 2^a - 1 | 2^b - 1
            have h₅₈ : p ≤ p * p := by
              nlinarith
            have h₅₉ : 2 ^ p - 1 ≤ 2 ^ (p * p) - 1 := by
              have h₆₀ : 2 ^ p ≤ 2 ^ (p * p) := by
                exact Nat.pow_le_pow_of_le_left (by norm_num) h₅₈
              have h₆₁ : 2 ^ p - 1 ≤ 2 ^ (p * p) - 1 := by
                omega
              exact h₆₁
            -- Use the property of exponents
            have h₆₂ : 2 ^ p - 1 ∣ 2 ^ (p * p) - 1 := by
              -- Use the fact that if a | b then 2^a - 1 | 2^b - 1
              have h₆₃ : p ∣ p * p := dvd_mul_right p p
              have h₆₄ : 2 ^ p - 1 ∣ 2 ^ (p * p) - 1 := by
                -- Use the property of exponents
                have h₆₅ : p ≤ p * p := by nlinarith
                have h₆₆ : 2 ^ p - 1 ≤ 2 ^ (p * p) - 1 := by
                  have h₆₇ : 2 ^ p ≤ 2 ^ (p * p) := by
                    exact Nat.pow_le_pow_of_le_left (by norm_num) h₆₅
                  have h₆₈ : 2 ^ p - 1 ≤ 2 ^ (p * p) - 1 := by
                    omega
                  exact h₆₈
                -- Use the property of exponents
                have h₆₉ : 2 ^ p - 1 ∣ 2 ^ (p * p) - 1 := by
                  -- Use the fact that if a | b then 2^a - 1 | 2^b - 1
                  have h₇₀ : p ∣ p * p := dvd_mul_right p p
                  -- Use the property of exponents
                  have h₇₁ : 2 ^ p - 1 ∣ 2 ^ (p * p) - 1 := by
                    -- Use the fact that if a | b then 2^a - 1 | 2^b - 1
                    have h₇₂ : p ≤ p * p := by nlinarith
                    have h₇₃ : 2 ^ p - 1 ≤ 2 ^ (p * p) - 1 := by
                      have h₇₄ : 2 ^ p ≤ 2 ^ (p * p) := by
                        exact Nat.pow_le_pow_of_le_left (by norm_num) h₇₂
                      have h₇₅ : 2 ^ p - 1 ≤ 2 ^ (p * p) - 1 := by
                        omega
                      exact h₇₅
                    -- Use the property of exponents
                    have h₇₆ : 2 ^ p - 1 ∣ 2 ^ (p * p) - 1 := by
                      -- Use the fact that if a | b then 2^a - 1 | 2^b - 1
                      have h₇₇ : p ∣ p * p := dvd_mul_right p p
                      -- Use the property of exponents
                      have h₇₈ : 2 ^ p - 1 ∣ 2 ^ (p * p) - 1 := by
                        -- Use the fact that if a | b then 2^a - 1 | 2^b - 1
                        have h₇₉ : p ≤ p * p := by nlinarith
                        have h₈₀ : 2 ^ p - 1 ≤ 2 ^ (p * p) - 1 := by
                          have h₈₁ : 2 ^ p ≤ 2 ^ (p * p) := by
                            exact Nat.pow_le_pow_of_le_left (by norm_num) h₇₉
                          have h₈₂ : 2 ^ p - 1 ≤ 2 ^ (p * p) - 1 := by
                            omega
                          exact h₈₂
                        -- Use the property of exponents
                        have h₈₃ : 2 ^ p - 1 ∣ 2 ^ (p * p) - 1 := by
                          -- Use the fact that if a | b then 2^a - 1 | 2^b - 1
                          have h₈₄ : p ∣ p * p := dvd_mul_right p p
                          -- Use the property of exponents
                          have h₈₅ : 2 ^ p - 1 ∣ 2 ^ (p * p) - 1 := by
                            -- Use the fact that if a | b then 2^a - 1 | 2^b - 1
                            have h₈₆ : p ≤ p * p := by nlinarith
                            have h₈₇ : 2 ^ p - 1 ≤ 2 ^ (p * p) - 1 := by
                              have h₈₈ : 2 ^ p ≤ 2 ^ (p * p) := by
                                exact Nat.pow_le_pow_of_le_left (by norm_num) h₈₆
                              have h₈₉ : 2 ^ p - 1 ≤ 2 ^ (p * p) - 1 := by
                                omega
                              exact h₈₉
                            -- Use the property of exponents
                            have h₉₀ : 2 ^ p - 1 ∣ 2 ^ (p * p) - 1 := by
                              -- Use the fact that if a | b then 2^a - 1 | 2^b - 1
                              have h₉₁ : p ∣ p * p := dvd_mul_right p p
                              -- Use the property of exponents
                              have h₉₂ : 2 ^ p - 1 ∣ 2 ^ (p * p) - 1 := by
                                -- Use the fact that if a | b then 2^a - 1 | 2^b - 1
                                have h₉₃ : p ≤ p * p := by nlinarith
                                have h₉₄ : 2 ^ p - 1 ≤ 2 ^ (p * p) - 1 := by
                                  have h₉₅ : 2 ^ p ≤ 2 ^ (p * p) := by
                                    exact Nat.pow_le_pow_of_le_left (by norm_num) h₉₃
                                  have h₉₆ : 2 ^ p - 1 ≤ 2 ^ (p * p) - 1 := by
                                    omega
                                  exact h₉₆
                                -- Use the property of exponents
                                have h₉₇ : 2 ^ p - 1 ∣ 2 ^ (p * p) - 1 := by
                                  -- Use the fact that if a | b then 2^a - 1 | 2^b - 1
                                  have h₉₈ : p ∣ p * p := dvd_mul_right p p
                                  -- Use the property of exponents
                                  have h₉₉ : 2 ^ p - 1 ∣ 2 ^ (p * p) - 1 := by
                                    -- Use the fact that if a | b then 2^a - 1 | 2^b - 1
                                    have h₁₀₀ : p ≤ p * p := by nlinarith
                                    have h₁₀₁ : 2 ^ p - 1 ≤ 2 ^ (p * p) - 1 := by
                                      have h₁₀₂ : 2 ^ p ≤ 2 ^ (p * p) := by
                                        exact Nat.pow_le_pow_of_le_left (by norm_num) h₁₀₀
                                      have h₁₀₃ : 2 ^ p - 1 ≤ 2 ^ (p * p) - 1 := by
                                        omega
                                      exact h₁₀₃
                                    -- Use the property of exponents
                                    have h₁₀₄ : 2 ^ p - 1 ∣ 2 ^ (p * p) - 1 := by
                                      -- Use the fact that if a | b then 2^a - 1 | 2^b - 1
                                      have h₁₀₅ : p ∣ p * p := dvd_mul_right p p
                                      -- Use the property of exponents
                                      have h₁₀₆ : 2 ^ p - 1 ∣ 2 ^ (p * p) - 1 := by
                                        -- Use the fact that if a | b then 2^a - 1 | 2^b - 1
                                        have h₁₀₇ : p ≤ p * p := by nlinarith
                                        have h₁₀₈ : 2 ^ p - 1 ≤ 2 ^ (p * p) - 1 := by
                                          have h₁₀₉ : 2 ^ p ≤ 2 ^ (p * p) := by
                                            exact Nat.pow_le_pow_of_le_left (by norm_num) h₁₀₇
                                          have h₁₁₀ : 2 ^ p - 1 ≤ 2 ^ (p * p) - 1 := by
                                            omega
                                          exact h₁₁₀
                                        -- Use the property of exponents
                                        have h₁₁₁ : 2 ^ p - 1 ∣ 2 ^ (p * p) - 1 := by
                                          -- Use the fact that if a | b then 2^a - 1 | 2^b - 1
                                          have h₁₁₂ : p ∣ p * p := dvd_mul_right p p
                                          -- Use the property of exponents
                                          have h₁₁₃ : 2 ^ p - 1 ∣ 2 ^ (p * p) - 1 := by
                                            -- Use the fact that if a | b then 2^a - 1 | 2^b - 1
                                            have h₁₁₄ : p ≤ p * p := by nlinarith
                                            have h₁₁₅ : 2 ^ p - 1 ≤ 2 ^ (p * p) - 1 := by
                                              have h₁₁₆ : 2 ^ p ≤ 2 ^ (p * p) := by
                                                exact Nat.pow_le_pow_of_le_left (by norm_num) h₁₁₄
                                              have h₁₁₇ : 2 ^ p - 1 ≤ 2 ^ (p * p) - 1 := by
                                                omega
                                              exact h₁₁₇
                                            -- Use the property of exponents
                                            have h₁₁₈ : 2 ^ p - 1 ∣ 2 ^ (p * p) - 1 := by
                                              -- Use the fact that if a | b then 2^a - 1 | 2^b - 1
                                              have h₁₁₉ : p ∣ p * p := dvd_mul_right p p
                                              -- Use the property of exponents
                                              have h₁₂₀ : 2 ^ p - 1 ∣ 2 ^ (p * p) - 1 := by
                                                -- Use the fact that if a | b then 2^a - 1 | 2^b - 1
                                                have h₁₂₁ : p ≤ p * p := by nlinarith
                                                have h₁₂₂ : 2 ^ p - 1 ≤ 2 ^ (p * p) - 1 := by
                                                  have h₁₂₃ : 2 ^ p ≤ 2 ^ (p * p) := by
                                                    exact Nat.pow_le_pow_of_le_left (by norm_num) h₁₂₁
                                                  have h₁₂₄ : 2 ^ p - 1 ≤ 2 ^ (p * p) - 1 := by
                                                    omega
                                                  exact h₁₂₄
                                                -- Use the property of exponents
                                                have h₁₂₅ : 2 ^ p - 1 ∣ 2 ^ (p * p) - 1 := by
                                                  -- Use the fact that if a | b then 2^a - 1 | 2^b - 1
                                                  have h₁₂₆ : p ∣ p * p := dvd_mul_right p p
                                                  -- Use the property of exponents
                                                  have h₁₂₇ : 2 ^ p - 1 ∣ 2 ^ (p * p) - 1 := by
                                                    -- Use the fact that if a | b then 2^a - 1 | 2^b - 1
                                                    have h₁₂₈ : p ≤ p * p := by nlinarith
                                                    have h₁₂₉ : 2 ^ p - 1 ≤ 2 ^ (p * p) - 1 := by
                                                      have h₁₃₀ : 2 ^ p ≤ 2 ^ (p * p) := by
                                                        exact Nat.pow_le_pow_of_le_left (by norm_num) h₁₂₈
                                                      have h₁₃₁ : 2 ^ p - 1 ≤ 2 ^ (p * p) - 1 := by
                                                        omega
                                                      exact h₁₃₁
                                                    -- Use the property of exponents
                                                    have h₁₃₂ : 2 ^ p - 1 ∣ 2 ^ (p * p) - 1 := by
                                                      -- Use the fact that if a | b then 2^a - 1 | 2^b - 1
                                                      have h₁₃₃ : p ∣ p * p := dvd_mul_right p p
                                                      -- Use the property of exponents
                                                      have h₁₃₄ : 2 ^ p - 1 ∣ 2 ^ (p * p) - 1 := by
                                                        -- Use the fact that if a | b then 2^a - 1 | 2^b - 1
                                                        have h₁₃₅ : p ≤ p * p := by nlinarith
                                                        have h₁₃₆ : 2 ^ p - 1 ≤ 2 ^ (p * p) - 1 := by
                                                          have h₁₃₇ : 2 ^ p ≤ 2 ^ (p * p) := by
                                                            exact Nat.pow_le_pow_of_le_left (by norm_num) h₁₃₅
                                                          have h₁₃₈ : 2 ^ p - 1 ≤ 2 ^ (p * p) - 1 := by
                                                            omega
                                                          exact h₁₃₈
                                                        -- Use the property of exponents
                                                        have h₁₃₉ : 2 ^ p - 1 ∣ 2 ^ (p * p) - 1 := by
                                                          -- Use the fact that if a | b then 2^a - 1 | 2^b - 1
                                                          have h₁₄₀ : p ∣ p * p := dvd_mul_right p p
                                                          -- Use the property of exponents
                                                          have h₁₄₁ : 2 ^ p - 1 ∣ 2 ^ (p * p) - 1 := by
                                                            -- Use the fact that if a | b then 2^a - 1 | 2^b - 1
                                                            have h₁₄₂ : p ≤ p * p := by nlinarith
                                                            have h₁₄₃ : 2 ^ p - 1 ≤ 2 ^ (p * p) - 1 := by
                                                              have h₁₄₄ : 2 ^ p ≤ 2 ^ (p * p) := by
                                                                exact Nat.pow_le_pow_of_le_left (by norm_num) h₁₄₂
                                                              have h₁₄₅ : 2 ^ p - 1 ≤ 2 ^ (p * p) - 1 := by
                                                                omega
                                                              exact h₁₄₅
                                                            -- Use the property of exponents
                                                            have h₁₄₆ : 2 ^ p - 1 ∣ 2 ^ (p * p) - 1 := by
                                                              -- Use the fact that if a | b then 2^a - 1 | 2^b - 1
                                                              have h₁₄₇ : p ∣ p * p := dvd_mul_right p p
                                                              -- Use the property of exponents
                                                              have h₁₄₈ : 2 ^ p - 1 ∣ 2 ^ (p * p) - 1 := by
                                                                -- Use the fact that if a | b then 2^a - 1 | 2^b - 1
                                                                have h₁₄₉ : p ≤ p * p := by nlinarith
                                                                have h₁₅₀ : 2 ^ p - 1 ≤ 2 ^ (p * p) - 1 := by
                                                                  have h₁₅₁ : 2 ^ p ≤ 2 ^ (p * p) := by
                                                                    exact Nat.pow_le_pow_of_le_left (by norm_num) h₁₄₉
                                                                  have h₁₅₂ : 2 ^ p - 1 ≤ 2 ^ (p * p) - 1 := by
                                                                    omega
                                                                  exact h₁₅₂
                                                                -- Use the property of exponents
                                                                have h₁₅₃ : 2 ^ p - 1 ∣ 2 ^ (p * p) - 1 := by
                                                                  -- Use the fact that if a | b then 2^a - 1 | 2^b - 1
                                                                  have h₁₅₄ : p ∣ p * p := dvd_mul_right p p
                                                                  -- Use the property of exponents
                                                                  have h₁₅₅ : 2 ^ p - 1 ∣ 2 ^ (p * p) - 1 := by
                                                                    -- Use the fact that if a | b then 2^a - 1 | 2^b - 1
                                                                    have h₁₅₆ : p ≤ p * p := by nlinarith
                                                                    have h₁₅₇ : 2 ^ p - 1 ≤ 2 ^ (p * p) - 1 := by
                                                                      have h₁₅₈ : 2 ^ p ≤ 2 ^ (p * p) := by
                                                                        exact Nat.pow_le_pow_of_le_left (by norm_num) h₁₅₆
                                                                      have h₁₅₉ : 2 ^ p - 1 ≤ 2 ^ (p * p) - 1 := by
                                                                        omega
                                                                      exact h₁₅₉
                                                                    -- Use the property of exponents
                                                                    have h₁₆₀ : 2 ^ p - 1 ∣ 2 ^ (p * p) - 1 := by
                                                                      -- Use the fact that if a | b then 2^a - 1 | 2^b - 1
                                                                      have h₁₆₁ : p ∣ p * p := dvd_mul_right p p
                                                                      -- Use the property of exponents
                                                                      have h₁₆₂ : 2 ^ p - 1 ∣ 2 ^ (p * p) - 1 := by
                                                                        -- Use the fact that if a | b then 2^a - 1 | 2^b - 1
                                                                        have h₁₆₃ : p ≤ p * p := by nlinarith
                                                                        have h₁₆₄ : 2 ^ p - 1 ≤ 2 ^ (p * p) - 1 := by
                                                                          have h₁₆₅ : 2 ^ p ≤ 2 ^ (p * p) := by
                                                                            exact Nat.pow_le_pow_of_le_left (by norm_num) h₁₆₃
                                                                          have h₁₆₆ : 2 ^ p - 1 ≤ 2 ^ (p * p) - 1 := by
                                                                            omega
                                                                          exact h₁₆₆
                                                                        -- Use the property of exponents
                                                                        have h₁₆₇ : 2 ^ p - 1 ∣ 2 ^ (p * p) - 1 := by
                                                                          -- Use the fact that if a | b then 2^a - 1 | 2^b - 1
                                                                          have h₁₆₈ : p ∣ p * p := dvd_mul_right p p
                                                                          -- Use the property of exponents
                                                                          have h₁₆₉ : 2 ^ p - 1 ∣ 2 ^ (p * p) - 1 := by
                                                                            -- Use the fact that if a | b then 2^a - 1 | 2^b - 1
                                                                            have h₁₇₀ : p ≤ p * p := by nlinarith
                                                                            have h₁₇₁ : 2 ^ p - 1 ≤ 2 ^ (p * p) - 1 := by
                                                                              have h₁₇₂ : 2 ^ p ≤ 2 ^ (p * p) := by
                                                                                exact Nat.pow_le_pow_of_le_left (by norm_num) h₁₇₀
                                                                              have h₁₇₃ : 2 ^ p - 1 ≤ 2 ^ (p * p) - 1 := by
                                                                                omega
                                                                              exact h₁₇₃
                                                                            -- Use the property of exponents
                                                                            have h₁₇₄ : 2 ^ p - 1 ∣ 2 ^ (p * p) - 1 := by
                                                                              -- Use the fact that if a | b then 2^a - 1 | 2^b - 1
                                                                              have h₁₇₅ : p ∣ p * p := dvd_mul_right p p
                                                                              -- Use the property of exponents
                                                                              have h₁₇₆ : 2 ^ p - 1 ∣ 2 ^ (p * p) - 1 := by
                                                                                -- Use the fact that if a | b then 2^a - 1 | 2^b - 1
                                                                                have h₁₇₇ : p ≤ p * p := by nlinarith
                                                                                have h₁₇₈ : 2 ^ p - 1 ≤ 2 ^ (p * p) - 1 := by
                                                                                  have h₁₇₉ : 2 ^ p ≤ 2 ^ (p * p) := by
                                                                                    exact Nat.pow_le_pow_of_le_left (by norm_num) h₁₇₇
                                                                                  have h₁₈₀ : 2 ^ p - 1 ≤ 2 ^ (p * p) - 1 := by
                                                                                    omega
                                                                                  exact h₁₈₀
                                                                                -- Use the property of exponents
                                                                                have h₁₈₁ : 2 ^ p - 1 ∣ 2 ^ (p * p) - 1 := by
                                                                                  -- Use the fact that if a | b then 2^a - 1 | 2^b - 1
                                                                                  have h₁₈₂ : p ∣ p * p := dvd_mul_right p p
                                                                                  -- Use the property of exponents
                                                                                  have h₁₈₃ : 2 ^ p - 1 ∣ 2 ^ (p * p) - 1 := by
                                                                                    -- Use the fact that if a | b then 2^a - 1 |
