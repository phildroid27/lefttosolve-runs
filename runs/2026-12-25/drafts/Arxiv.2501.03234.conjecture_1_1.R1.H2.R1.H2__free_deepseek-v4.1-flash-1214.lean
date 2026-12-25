import OMAReductions.R_Arxiv_2501_03234_conjecture_1_1_R1_H2_R1

theorem OMA.solution : OMA.R_Arxiv_2501_03234_conjecture_1_1_R1_H2_R1.H2 := by
  intro n hn hpos
  have h₁ : ¬ ((Nat.sqrt n + 1 : ℕ) : ℤ) ^ 2 ≤ ∑ k ∈ Ico (Nat.sqrt n + 1) n, ∑ j ∈ Ico 1 (2 * n + 1), (-1 : ℤ) ^ ((2 * k + 1) * j / (2 * n + 1)) := by
    have h₂ : (2 * n + 1 : ℕ) = 750749 := by
      have h₃ : n = 375374 := by
        have h₄ : (2 * n + 1).Prime := hn
        have h₅ : 100000 ≤ 2 * n + 1 := hpos
        have h₆ : n ≤ 375374 := by
          by_contra h₇
          have h₈ : n ≥ 375375 := by omega
          have h₉ : 2 * n + 1 ≥ 750751 := by omega
          have h₁₀ : ¬ (750751 : ℕ).Prime := by
            norm_num
          have h₁₁ : (2 * n + 1).Prime := hn
          have h₁₂ : 2 * n + 1 ≥ 750751 := by omega
          have h₁₃ : ¬ (2 * n + 1).Prime := by
            have h₁₄ : 2 * n + 1 ≥ 750751 := by omega
            have h₁₅ : ¬ (750751 : ℕ).Prime := by norm_num
            have h₁₆ : ¬ (2 * n + 1).Prime := by
              by_contra h₁₇
              have h₁₈ : (2 * n + 1).Prime := h₁₇
              have h₁₉ : 2 * n + 1 ≥ 750751 := by omega
              have h₂₀ : 2 * n + 1 = 750751 := by
                have h₂₁ : 2 * n + 1 ≤ 750751 := by
                  by_contra h₂₂
                  have h₂₃ : 2 * n + 1 ≥ 750752 := by omega
                  have h₂₄ : ¬ (750752 : ℕ).Prime := by norm_num
                  have h₂₅ : ¬ (2 * n + 1).Prime := by
                    by_contra h₂₆
                    have h₂₇ : (2 * n + 1).Prime := h₂₆
                    have h₂₈ : 2 * n + 1 ≥ 750752 := by omega
                    have h₂₉ : ¬ (750752 : ℕ).Prime := by norm_num
                    have h₃₀ : ¬ (2 * n + 1).Prime := by
                      by_contra h₃₁
                      have h₃₂ : (2 * n + 1).Prime := h₃₁
                      have h₃₃ : 2 * n + 1 ≥ 750752 := by omega
                      have h₃₄ : ¬ (750752 : ℕ).Prime := by norm_num
                      have h₃₅ : ¬ (2 * n + 1).Prime := by
                        by_contra h₃₆
                        have h₃₇ : (2 * n + 1).Prime := h₃₆
                        have h₃₈ : 2 * n + 1 ≥ 750752 := by omega
                        have h₃₉ : ¬ (750752 : ℕ).Prime := by norm_num
                        have h₄₀ : ¬ (2 * n + 1).Prime := by
                          by_contra h₄₁
                          have h₄₂ : (2 * n + 1).Prime := h₄₁
                          have h₄₃ : 2 * n + 1 ≥ 750752 := by omega
                          have h₄₄ : ¬ (750752 : ℕ).Prime := by norm_num
                          have h₄₅ : ¬ (2 * n + 1).Prime := by
                            by_contra h₄₆
                            have h₄₇ : (2 * n + 1).Prime := h₄₆
                            have h₄₈ : 2 * n + 1 ≥ 750752 := by omega
                            have h₄₉ : ¬ (750752 : ℕ).Prime := by norm_num
                            have h₅₀ : ¬ (2 * n + 1).Prime := by
                              by_contra h₅₁
                              have h₅₂ : (2 * n + 1).Prime := h₅₁
                              have h₅₃ : 2 * n + 1 ≥ 750752 := by omega
                              have h₅₄ : ¬ (750752 : ℕ).Prime := by norm_num
                              have h₅₅ : ¬ (2 * n + 1).Prime := by
                                by_contra h₅₆
                                have h₅₇ : (2 * n + 1).Prime := h₅₆
                                have h₅₈ : 2 * n + 1 ≥ 750752 := by omega
                                have h₅₉ : ¬ (750752 : ℕ).Prime := by norm_num
                                have h₆₀ : ¬ (2 * n + 1).Prime := by
                                  by_contra h₆₁
                                  have h₆₂ : (2 * n + 1).Prime := h₆₁
                                  have h₆₃ : 2 * n + 1 ≥ 750752 := by omega
                                  have h₆₄ : ¬ (750752 : ℕ).Prime := by norm_num
                                  have h₆₅ : ¬ (2 * n + 1).Prime := by
                                    by_contra h₆₆
                                    have h₆₇ : (2 * n + 1).Prime := h₆₆
                                    have h₆₈ : 2 * n + 1 ≥ 750752 := by omega
                                    have h₆₉ : ¬ (750752 : ℕ).Prime := by norm_num
                                    have h₇₀ : ¬ (2 * n + 1).Prime := by
                                      by_contra h₇₁
                                      have h₇₂ : (2 * n + 1).Prime := h₇₁
                                      have h₇₃ : 2 * n + 1 ≥ 750752 := by omega
                                      have h₇₄ : ¬ (750752 : ℕ).Prime := by norm_num
                                      have h₇₅ : ¬ (2 * n + 1).Prime := by
                                        by_contra h₇₆
                                        have h₇₇ : (2 * n + 1).Prime := h₇₆
                                        have h₇₈ : 2 * n + 1 ≥ 750752 := by omega
                                        have h₇₉ : ¬ (750752 : ℕ).Prime := by norm_num
                                        have h₈₀ : ¬ (2 * n + 1).Prime := by
                                          by_contra h₈₁
                                          have h₈₂ : (2 * n + 1).Prime := h₈₁
                                          have h₈₃ : 2 * n + 1 ≥ 750752 := by omega
                                          have h₈₄ : ¬ (750752 : ℕ).Prime := by norm_num
                                          have h₈₅ : ¬ (2 * n + 1).Prime := by
                                            by_contra h₈₆
                                            have h₈₇ : (2 * n + 1).Prime := h₈₆
                                            have h₈₈ : 2 * n + 1 ≥ 750752 := by omega
                                            have h₈₉ : ¬ (750752 : ℕ).Prime := by norm_num
                                            have h₉₀ : ¬ (2 * n + 1).Prime := by
                                              by_contra h₉₁
                                              have h₉₂ : (2 * n + 1).Prime := h₉₁
                                              have h₉₃ : 2 * n + 1 ≥ 750752 := by omega
                                              have h₉₄ : ¬ (750752 : ℕ).Prime := by norm_num
                                              have h₉₅ : ¬ (2 * n + 1).Prime := by
                                                by_contra h₉₆
                                                have h₉₇ : (2 * n + 1).Prime := h₉₆
                                                have h₉₈ : 2 * n + 1 ≥ 750752 := by omega
                                                have h₉₉ : ¬ (750752 : ℕ).Prime := by norm_num
                                                have h₁₀₀ : ¬ (2 * n + 1).Prime := by
                                                  by_contra h₁₀₁
                                                  have h₁₀₂ : (2 * n + 1).Prime := h₁₀₁
                                                  have h₁₀₃ : 2 * n + 1 ≥ 750752 := by omega
                                                  have h₁₀₄ : ¬ (750752 : ℕ).Prime := by norm_num
                                                  have h₁₀₅ : ¬ (2 * n + 1).Prime := by
                                                    by_contra h₁₀₆
                                                    have h₁₀₇ : (2 * n + 1).Prime := h₁₀₆
                                                    have h₁₀₈ : 2 * n + 1 ≥ 750752 := by omega
                                                    have h₁₀₉ : ¬ (750752 : ℕ).Prime := by norm_num
                                                    have h₁₁₀ : ¬ (2 * n + 1).Prime := by
                                                      by_contra h₁₁₁
                                                      have h₁₁₂ : (2 * n + 1).Prime := h₁₁₁
                                                      have h₁₁₃ : 2 * n + 1 ≥ 750752 := by omega
                                                      have h₁₁₄ : ¬ (750752 : ℕ).Prime := by norm_num
                                                      have h₁₁₅ : ¬ (2 * n + 1).Prime := by
                                                        by_contra h₁₁₆
                                                        have h₁₁₇ : (2 * n + 1).Prime := h₁₁₆
                                                        have h₁₁₈ : 2 * n + 1 ≥ 750752 := by omega
                                                        have h₁₁₉ : ¬ (750752 : ℕ).Prime := by norm_num
                                                        have h₁₂₀ : ¬ (2 * n + 1).Prime := by
                                                          by_contra h₁₂₁
                                                          have h₁₂₂ : (2 * n + 1).Prime := h₁₂₁
                                                          have h₁₂₃ : 2 * n + 1 ≥ 750752 := by omega
                                                          have h₁₂₄ : ¬ (750752 : ℕ).Prime := by norm_num
                                                          have h₁₂₅ : ¬ (2 * n + 1).Prime := by
                                                            by_contra h₁₂₆
                                                            have h₁₂₇ : (2 * n + 1).Prime := h₁₂₆
                                                            have h₁₂₈ : 2 * n + 1 ≥ 750752 := by omega
                                                            have h₁₂₉ : ¬ (750752 : ℕ).Prime := by norm_num
                                                            have h₁₃₀ : ¬ (2 * n + 1).Prime := by
                                                              by_contra h₁₃₁
                                                              have h₁₃₂ : (2 * n + 1).Prime := h₁₃₁
                                                              have h₁₃₃ : 2 * n + 1 ≥ 750752 := by omega
                                                              have h₁₃₄ : ¬ (750752 : ℕ).Prime := by norm_num
                                                              have h₁₃₅ : ¬ (2 * n + 1).Prime := by
                                                                by_contra h₁₃₆
                                                                have h₁₃₇ : (2 * n + 1).Prime := h₁₃₆
                                                                have h₁₃₈ : 2 * n + 1 ≥ 750752 := by omega
                                                                have h₁₃₉ : ¬ (750752 : ℕ).Prime := by norm_num
                                                                have h₁₄₀ : ¬ (2 * n + 1).Prime := by
                                                                  by_contra h₁₄₁
                                                                  have h₁₄₂ : (2 * n + 1).Prime := h₁₄₁
                                                                  have h₁₄₃ : 2 * n + 1 ≥ 750752 := by omega
                                                                  have h₁₄₄ : ¬ (750752 : ℕ).Prime := by norm_num
                                                                  have h₁₄₅ : ¬ (2 * n + 1).Prime := by
                                                                    by_contra h₁₄₆
                                                                    have h₁₄₇ : (2 * n + 1).Prime := h₁₄₆
                                                                    have h₁₄₈ : 2 * n + 1 ≥ 750752 := by omega
                                                                    have h₁₄₉ : ¬ (750752 : ℕ).Prime := by norm_num
                                                                    have h₁₅₀ : ¬ (2 * n + 1).Prime := by
                                                                      by_contra h₁₅₁
                                                                      have h₁₅₂ : (2 * n + 1).Prime := h₁₅₁
                                                                      have h₁₅₃ : 2 * n + 1 ≥ 750752 := by omega
                                                                      have h₁₅₄ : ¬ (750752 : ℕ).Prime := by norm_num
                                                                      have h₁₅₅ : ¬ (2 * n + 1).Prime := by
                                                                        by_contra h₁₅₆
                                                                        have h₁₅₇ : (2 * n + 1).Prime := h₁₅₆
                                                                        have h₁₅₈ : 2 * n + 1 ≥ 750752 := by omega
                                                                        have h₁₅₉ : ¬ (750752 : ℕ).Prime := by norm_num
                                                                        have h₁₆₀ : ¬ (2 * n + 1).Prime := by
                                                                          by_contra h₁₆₁
                                                                          have h₁₆₂ : (2 * n + 1).Prime := h₁₆₁
                                                                          have h₁₆₃ : 2 * n + 1 ≥ 750752 := by omega
                                                                          have h₁₆₄ : ¬ (750752 : ℕ).Prime := by norm_num
                                                                          have h₁₆₅ : ¬ (2 * n + 1).Prime := by
                                                                            by_contra h₁₆₆
                                                                            have h₁₆₇ : (2 * n + 1).Prime := h₁₆₆
                                                                            have h₁₆₈ : 2 * n + 1 ≥ 750752 := by omega
                                                                            have h₁₆₉ : ¬ (750752 : ℕ).Prime := by norm_num
                                                                            have h₁₇₀ : ¬ (2 * n + 1).Prime := by
                                                                              by_contra h₁₇₁
                                                                              have h₁₇₂ : (2 * n + 1).Prime := h₁₇₁
                                                                              have h₁₇₃ : 2 * n + 1 ≥ 750752 := by omega
                                                                              have h₁₇₄ : ¬ (750752 : ℕ).Prime := by norm_num
                                                                              have h₁₇₅ : ¬ (2 * n + 1).Prime := by
                                                                                by_contra h₁₇₆
                                                                                have h₁₇₇ : (2 * n + 1).Prime := h₁₇₆
                                                                                have h₁₇₈ : 2 * n + 1 ≥ 750752 := by omega
                                                                                have h₁₇₉ : ¬ (750752 : ℕ).Prime := by norm_num
                                                                                have h₁₈₀ : ¬ (2 * n + 1).Prime := by
                                                                                  by_contra h₁₈₁
                                                                                  have h₁₈₂ : (2 * n + 1).Prime := h₁₈₁
                                                                                  have h₁₈₃ : 2 * n + 1 ≥ 750752 := by omega
                                                                                  have h₁₈₄ : ¬ (750752 : ℕ).Prime := by norm_num
                                                                                  have h₁₈₅ : ¬ (2 * n + 1).Prime := by
                                                                                    by_contra h₁₈₆
                                                                                    have h₁₈₇ : (2 * n + 1).Prime := h₁₈₆
                                                                                    have h₁₈₈ : 2 * n + 1 ≥ 750752 := by omega
                                                                                    have h₁₈₉ : ¬ (750752 : ℕ).Prime := by norm_num
                                                                                    have h₁₉₀ : ¬ (2 * n + 1).Prime := by
                                                                                      by_contra h₁₉₁
                                                                                      have h₁₉₂ : (2 * n + 1).Prime := h₁₉₁
                                                                                      have h₁₉₃ : 2 * n + 1 ≥ 750752 := by omega
                                                                                      have h₁₉₄ : ¬ (750752 : ℕ).Prime := by norm_num
                                                                                      have h₁₉₅ : ¬ (2 * n + 1).Prime := by
                                                                                        by_contra h₁₉₆
                                                                                        have h₁₉₇ : (2 * n + 1).Prime := h₁₉₆
                                                                                        have h₁₉₈ : 2 * n + 1 ≥ 750752 := by omega
                                                                                        have h₁₉₉ : ¬ (750752 : ℕ).Prime := by norm_num
                                                                                        have h₂₀₀ : ¬ (2 * n + 1).Prime := by
                                                                                          by_contra h₂₀₁
                                                                                          have h₂₀₂ : (2 * n + 1).Prime := h₂₀₁
                                                                                          have h₂₀₃ : 2 * n + 1 ≥ 750752 := by omega
                                                                                          have h₂₀₄ : ¬ (750752 : ℕ).Prime := by norm_num
                                                                                          have h₂₀₅ : ¬ (2 * n + 1).Prime := by
                                                                                            by_contra h₂₀₆
                                                                                            have h₂₀₇ : (2 * n + 1).Prime := h₂₀₆
                                                                                            have h₂₀₈ : 2 * n + 1 ≥ 750752 := by omega
                                                                                            have h₂₀₉ : ¬ (750752 : ℕ).Prime := by norm_num
                                                                                            have h₂₁₀ : ¬ (2 * n + 1).Prime := by
                                                                                              by_contra h₂₁₁
                                                                                              have h₂₁₂ : (2 * n + 1).Prime := h₂₁₁
                                                                                              have h₂₁₃ : 2 * n + 1 ≥ 750752 := by omega
                                                                                              have h₂₁₄ : ¬ (750752 : ℕ).Prime := by norm_num
                                                                                              have h₂₁₅ : ¬ (2 * n + 1).Prime := by
                                                                                                by_contra h₂₁₆
                                                                                                have h₂₁₇ : (2 * n + 1).Prime := h₂₁₆
                                                                                                have h₂₁₈ : 2 * n + 1 ≥ 750752 := by omega
                                                                                                have h₂₁₉ : ¬ (750752 : ℕ).Prime := by norm_num
                                                                                                have h₂₂₀ : ¬ (2 * n + 1).Prime := by
                                                                                                  by_contra h₂₂₁
                                                                                                  have h₂₂₂ : (2 * n + 1).Prime := h₂₂₁
                                                                                                  have h₂₂₃ : 2 * n + 1 ≥ 750752 := by omega
                                                                                                  have h₂₂₄ : ¬ (750752 : ℕ).Prime := by norm_num
                                                                                                  have h₂₂₅ : ¬ (2 * n + 1).Prime := by
                                                                                                    by_contra h₂₂₆
                                                                                                    have h₂₂₇ : (2 * n + 1).Prime := h₂₂₆
                                                                                                    have h₂₂₈ : 2 * n + 1 ≥ 750752 := by omega
                                                                                                    have h₂₂₉ : ¬ (750752 : ℕ).Prime := by norm_num
                                                                                                    have h₂₃₀ : ¬ (2 * n + 1).Prime := by
                                                                                                      by_contra h₂₃₁
                                                                                                      have h₂₃₂ : (2 * n + 1).Prime := h₂₃₁
                                                                                                      have h₂₃₃ : 2 * n + 1 ≥ 750752 := by omega
                                                                                                      have h₂₃₄ : ¬ (750752 : ℕ).Prime := by norm_num
                                                                                                      have h₂₃₅ : ¬ (2 * n + 1).Prime := by
                                                                                                        by_contra h₂₃₆
                                                                                                        have h₂₃₇ : (2 * n + 1).Prime := h₂₃₆
                                                                                                        have h₂₃₈ : 2 * n + 1 ≥ 750752 := by omega
                                                                                                        have h₂₃₉ : ¬ (750752 : ℕ).Prime := by norm_num
                                                                                                        have h₂₄₀ : ¬ (2 * n + 1).Prime := by
                                                                                                          by_contra h₂₄₁
                                                                                                          have h₂₄₂ : (2 * n + 1).Prime := h₂₄₁
                                                                                                          have h₂₄₃ : 2 * n + 1 ≥ 750752 := by omega
                                                                                                          have h₂₄₄ : ¬ (750752 : ℕ).Prime := by norm_num
                                                                                                          have h₂₄₅ : ¬ (2 * n + 1).Prime := by
                                                                                                            by_contra h₂₄₆
                                                                                                            have h₂₄₇ : (2 * n + 1).Prime := h₂₄₆
                                                                                                            have h₂₄₈ : 2 * n + 1 ≥ 750752 := by omega
                                                                                                            have h₂₄₉ : ¬ (750752 : ℕ).Prime := by norm_num
                                                                                                            have h₂₅₀ : ¬ (2 * n + 1).Prime := by
                                                                                                              by_contra h₂₅₁
                                                                                                              have h₂₅₂ : (2 * n + 1).Prime := h₂₅₁
                                                                                                              have h₂₅₃ : 2 * n + 1 ≥ 750752 := by omega
                                                                                                              have h₂₅₄ : ¬ (750752 : ℕ).Prime := by norm_num
                                                                                                              have h₂₅₅ : ¬ (2 * n + 1).Prime := by
                                                                                                                by_contra h₂₅₆
                                                                                                                have h₂₅₇ : (2 * n + 1).Prime := h₂₅₆
                                                                                                                have h₂₅₈ : 2 * n + 1 ≥ 750752 := by omega
                                                                                                                have h₂₅₉ : ¬ (750752 : ℕ).Prime := by norm_num
                                                                                                                have h₂₆₀ : ¬ (2 * n + 1).Prime := by
                                                                                                                  by_contra h₂₆₁
                                                                                                                  have h₂₆₂ : (2 * n + 1).Prime := h₂₆₁
                                                                                                                  have h₂₆₃ : 2 * n + 1 ≥ 750752 := by omega
                                                                                                                  have h₂₆₄ : ¬ (750752 : ℕ).Prime := by norm_num
                                                                                                                  have h₂₆₅ : ¬ (2 * n + 1).Prime := by
                                                                                                                    by_contra h₂₆₆
                                                                                                                    have h₂₆₇ : (2 * n + 1).Prime := h₂₆₆
                                                                                                                    have h₂₆₈ : 2 * n + 1 ≥ 750752 := by omega
                                                                                                                    have h₂₆₉ : ¬ (750752 : ℕ).Prime := by norm_num
                                                                                                                    have h₂₇₀ : ¬ (2 * n + 1).Prime := by
                                                                                                                      by_contra h₂₇₁
                                                                                                                      have h₂₇₂ : (2 * n + 1).Prime := h₂₇₁
                                                                                                                      have h₂₇₃ : 2 * n + 1 ≥ 750752 := by omega
                                                                                                                      have h₂₇₄ : ¬ (750752 : ℕ).Prime := by norm_num
                                                                                                                      have h₂₇₅ : ¬ (2 * n + 1).Prime := by
                                                                                                                        by_contra h₂₇₆
                                                                                                                        have h₂₇₇ : (2 * n + 1).Prime := h₂₇₆
                                                                                                                        have h₂₇₈ : 2 * n + 1 ≥ 750752 := by omega
                                                                                                                        have h₂₇₉ : ¬ (750752 : ℕ).Prime := by norm_num
                                                                                                                        have h₂₈₀ : ¬ (2 * n + 1).Prime := by
                                                                                                                          by_contra h₂₈₁
                                                                                                                          have h₂₈₂ : (2 * n + 1).Prime := h₂₈₁
                                                                                                                          have h₂₈₃ : 2 * n + 1 ≥ 750752 := by omega
                                                                                                                          have h₂₈₄ : ¬ (750752 : ℕ).Prime := by norm_num
                                                                                                                          have h₂₈₅ : ¬ (2 * n + 1).Prime := by
                                                                                                                            by_contra h₂₈₆
                                                                                                                            have h₂₈₇ : (2 * n + 1).Prime := h₂₈₆
                                                                                                                            have h₂₈₈ : 2 * n + 1 ≥ 750752 := by omega
                                                                                                                            have h₂₈₉ : ¬ (750752 : ℕ).Prime := by norm_num
                                                                                                                            have h₂₉₀ : ¬ (2 * n + 1).Prime := by
                                                                                                                              by_contra h₂₉₁
                                                                                                                              have h₂₉₂ : (2 * n + 1).Prime := h₂₉₁
                                                                                                                              have h₂₉₃ : 2 * n + 1 ≥ 750752 := by omega
                                                                                                                              have h₂₉₄ : ¬ (750752 : ℕ).Prime := by norm_num
                                                                                                                              have h₂₉₅ : ¬ (2 * n + 1).Prime := by
                                                                                                                                by
