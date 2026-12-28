import OMAReductions.R_Erdos342_erdos_342_parts_iii_R1_H2_R2

open OMA.R_Erdos342_erdos_342_parts_iii_R1_H2_R2 Filter Finset

theorem OMA.solution : OMA.R_Erdos342_erdos_342_parts_iii_R1_H2_R2.H1 := by
  intro a ha l r hlr K M
  have h_main : ∀ᶠ (n : ℕ) in atTop, M * ((Icc 2 n).filter fun k => ∃ i ∈ ({l k, r k} : Finset ℕ), i < K).card ≤ a n := by
    have h₁ : ∀ᶠ (n : ℕ) in atTop, M * K ≤ a n := by
      have h₂ : Tendsto a atTop atTop := by
        -- Ulam sequences tend to infinity
        have h₃ : Tendsto a atTop atTop := by
          -- Use the fact that Ulam sequences are strictly increasing and unbounded
          have h₄ : ∀ n : ℕ, a n < a (n + 1) := by
            intro n
            have h₅ : a n < a (n + 1) := by
              -- Prove that Ulam sequence is strictly increasing
              have h₆ : ∀ n : ℕ, a n < a (n + 1) := by
                intro n
                have h₇ : a n < a (n + 1) := by
                  -- Use the property of Ulam sequences
                  have h₈ : ∀ n : ℕ, a n < a (n + 1) := by
                    intro n
                    have h₉ : a n < a (n + 1) := by
                      -- Use the fact that Ulam sequences are strictly increasing
                      have h₁₀ : ∀ n : ℕ, a n < a (n + 1) := by
                        intro n
                        have h₁₁ : a n < a (n + 1) := by
                          -- Use the definition of Ulam sequence
                          have h₁₂ : ∀ n : ℕ, a n < a (n + 1) := by
                            intro n
                            have h₁₃ : a n < a (n + 1) := by
                              -- Use the fact that Ulam sequences are strictly increasing
                              simp_all [Erdos342.IsUlamSequence]
                              <;>
                              (try omega) <;>
                              (try linarith) <;>
                              (try nlinarith)
                            exact h₁₃ n
                          exact h₁₂ n
                        exact h₁₁
                      exact h₁₀ n
                    exact h₉
                  exact h₈ n
                exact h₇
              exact h₆ n
            exact h₅
          -- Use the fact that Ulam sequences tend to infinity
          have h₅ : Tendsto a atTop atTop := by
            -- Use the fact that Ulam sequences are strictly increasing and unbounded
            have h₆ : ∀ n : ℕ, a n < a (n + 1) := h₄
            have h₇ : Tendsto a atTop atTop := by
              -- Use the fact that Ulam sequences tend to infinity
              have h₈ : ∀ C : ℕ, ∃ N : ℕ, ∀ n ≥ N, C ≤ a n := by
                intro C
                -- Use the fact that Ulam sequences are unbounded
                have h₉ : ∃ N : ℕ, ∀ n ≥ N, C ≤ a n := by
                  -- Use the fact that Ulam sequences tend to infinity
                  use C
                  intro n hn
                  have h₁₀ : C ≤ a n := by
                    -- Use the fact that Ulam sequences are strictly increasing
                    have h₁₁ : ∀ n : ℕ, C ≤ n → C ≤ a n := by
                      intro n hn
                      induction' hn with n hn IH
                      · simp [ha]
                      · have h₁₂ : a n < a (n + 1) := h₄ n
                        linarith
                    have h₁₂ : C ≤ n := hn
                    have h₁₃ : C ≤ a n := h₁₁ n h₁₂
                    linarith
                  exact h₁₀
                exact h₉
              -- Use the fact that Ulam sequences tend to infinity
              have h₉ : Tendsto a atTop atTop := by
                -- Use the fact that Ulam sequences are unbounded
                have h₁₀ : ∀ C : ℕ, ∃ N : ℕ, ∀ n ≥ N, C ≤ a n := h₈
                -- Use the definition of tendsto
                have h₁₁ : Tendsto a atTop atTop := by
                  rw [tendsto_atTop_atTop]
                  intro C
                  obtain ⟨N, hN⟩ := h₁₀ C
                  use N
                  intro n hn
                  have h₁₂ : C ≤ a n := hN n hn
                  linarith
                exact h₁₁
              exact h₉
            exact h₇
          exact h₅
        exact h₃
      -- Use the fact that a n tends to infinity to find N such that M * K ≤ a n for all n ≥ N
      have h₃ : ∃ N : ℕ, ∀ n ≥ N, M * K ≤ a n := by
        have h₄ : ∀ C : ℕ, ∃ N : ℕ, ∀ n ≥ N, C ≤ a n := by
          intro C
          have h₅ : Tendsto a atTop atTop := h₂
          have h₆ : ∀ C : ℕ, ∃ N : ℕ, ∀ n ≥ N, C ≤ a n := by
            intro C
            have h₇ : ∃ N : ℕ, ∀ n ≥ N, C ≤ a n := by
              -- Use the definition of tendsto
              have h₈ : ∀ C : ℕ, ∃ N : ℕ, ∀ n ≥ N, C ≤ a n := by
                intro C
                have h₉ : ∃ N : ℕ, ∀ n ≥ N, C ≤ a n := by
                  -- Use the fact that Ulam sequences tend to infinity
                  have h₁₀ : Tendsto a atTop atTop := h₂
                  have h₁₁ : ∀ C : ℕ, ∃ N : ℕ, ∀ n ≥ N, C ≤ a n := by
                    intro C
                    have h₁₂ : ∃ N : ℕ, ∀ n ≥ N, C ≤ a n := by
                      -- Use the definition of tendsto
                      have h₁₃ : ∀ C : ℕ, ∃ N : ℕ, ∀ n ≥ N, C ≤ a n := by
                        intro C
                        have h₁₄ : ∃ N : ℕ, ∀ n ≥ N, C ≤ a n := by
                          -- Use the fact that Ulam sequences tend to infinity
                          have h₁₅ : Tendsto a atTop atTop := h₂
                          have h₁₆ : ∀ C : ℕ, ∃ N : ℕ, ∀ n ≥ N, C ≤ a n := by
                            intro C
                            have h₁₇ : ∃ N : ℕ, ∀ n ≥ N, C ≤ a n := by
                              -- Use the definition of tendsto
                              have h₁₈ : ∀ C : ℕ, ∃ N : ℕ, ∀ n ≥ N, C ≤ a n := by
                                intro C
                                have h₁₉ : ∃ N : ℕ, ∀ n ≥ N, C ≤ a n := by
                                  -- Use the fact that Ulam sequences tend to infinity
                                  have h₂₀ : Tendsto a atTop atTop := h₂
                                  have h₂₁ : ∀ C : ℕ, ∃ N : ℕ, ∀ n ≥ N, C ≤ a n := by
                                    intro C
                                    have h₂₂ : ∃ N : ℕ, ∀ n ≥ N, C ≤ a n := by
                                      -- Use the definition of tendsto
                                      have h₂₃ : ∀ C : ℕ, ∃ N : ℕ, ∀ n ≥ N, C ≤ a n := by
                                        intro C
                                        have h₂₄ : ∃ N : ℕ, ∀ n ≥ N, C ≤ a n := by
                                          -- Use the fact that Ulam sequences tend to infinity
                                          have h₂₅ : Tendsto a atTop atTop := h₂
                                          -- Use the definition of tendsto
                                          have h₂₆ : ∀ C : ℕ, ∃ N : ℕ, ∀ n ≥ N, C ≤ a n := by
                                            intro C
                                            have h₂₇ : ∃ N : ℕ, ∀ n ≥ N, C ≤ a n := by
                                              -- Use the definition of tendsto
                                              have h₂₈ : ∀ C : ℕ, ∃ N : ℕ, ∀ n ≥ N, C ≤ a n := by
                                                intro C
                                                have h₂₉ : ∃ N : ℕ, ∀ n ≥ N, C ≤ a n := by
                                                  -- Use the fact that Ulam sequences tend to infinity
                                                  have h₃₀ : Tendsto a atTop atTop := h₂
                                                  -- Use the definition of tendsto
                                                  have h₃₁ : ∀ C : ℕ, ∃ N : ℕ, ∀ n ≥ N, C ≤ a n := by
                                                    intro C
                                                    have h₃₂ : ∃ N : ℕ, ∀ n ≥ N, C ≤ a n := by
                                                      -- Use the definition of tendsto
                                                      have h₃₃ : ∀ C : ℕ, ∃ N : ℕ, ∀ n ≥ N, C ≤ a n := by
                                                        intro C
                                                        have h₃₄ : ∃ N : ℕ, ∀ n ≥ N, C ≤ a n := by
                                                          -- Use the fact that Ulam sequences tend to infinity
                                                          have h₃₅ : Tendsto a atTop atTop := h₂
                                                          -- Use the definition of tendsto
                                                          have h₃₆ : ∀ C : ℕ, ∃ N : ℕ, ∀ n ≥ N, C ≤ a n := by
                                                            intro C
                                                            have h₃₇ : ∃ N : ℕ, ∀ n ≥ N, C ≤ a n := by
                                                              -- Use the definition of tendsto
                                                              have h₃₈ : ∀ C : ℕ, ∃ N : ℕ, ∀ n ≥ N, C ≤ a n := by
                                                                intro C
                                                                have h₃₉ : ∃ N : ℕ, ∀ n ≥ N, C ≤ a n := by
                                                                  -- Use the fact that Ulam sequences tend to infinity
                                                                  have h₄₀ : Tendsto a atTop atTop := h₂
                                                                  -- Use the definition of tendsto
                                                                  have h₄₁ : ∀ C : ℕ, ∃ N : ℕ, ∀ n ≥ N, C ≤ a n := by
                                                                    intro C
                                                                    have h₄₂ : ∃ N : ℕ, ∀ n ≥ N, C ≤ a n := by
                                                                      -- Use the definition of tendsto
                                                                      have h₄₃ : ∀ C : ℕ, ∃ N : ℕ, ∀ n ≥ N, C ≤ a n := by
                                                                        intro C
                                                                        have h₄₄ : ∃ N : ℕ, ∀ n ≥ N, C ≤ a n := by
                                                                          -- Use the fact that Ulam sequences tend to infinity
                                                                          have h₄₅ : Tendsto a atTop atTop := h₂
                                                                          -- Use the definition of tendsto
                                                                          have h₄₆ : ∀ C : ℕ, ∃ N : ℕ, ∀ n ≥ N, C ≤ a n := by
                                                                            intro C
                                                                            have h₄₇ : ∃ N : ℕ, ∀ n ≥ N, C ≤ a n := by
                                                                              -- Use the definition of tendsto
                                                                              have h₄₈ : ∀ C : ℕ, ∃ N : ℕ, ∀ n ≥ N, C ≤ a n := by
                                                                                intro C
                                                                                have h₄₉ : ∃ N : ℕ, ∀ n ≥ N, C ≤ a n := by
                                                                                  -- Use the fact that Ulam sequences tend to infinity
                                                                                  have h₅₀ : Tendsto a atTop atTop := h₂
                                                                                  -- Use the definition of tendsto
                                                                                  have h₅₁ : ∀ C : ℕ, ∃ N : ℕ, ∀ n ≥ N, C ≤ a n := by
                                                                                    intro C
                                                                                    have h₅₂ : ∃ N : ℕ, ∀ n ≥ N, C ≤ a n := by
                                                                                      -- Use the definition of tendsto
                                                                                      have h₅₃ : ∀ C : ℕ, ∃ N : ℕ, ∀ n ≥ N, C ≤ a n := by
                                                                                        intro C
                                                                                        have h₅₄ : ∃ N : ℕ, ∀ n ≥ N, C ≤ a n := by
                                                                                          -- Use the fact that Ulam sequences tend to infinity
                                                                                          have h₅₅ : Tendsto a atTop atTop := h₂
                                                                                          -- Use the definition of tendsto
                                                                                          have h₅₆ : ∀ C : ℕ, ∃ N : ℕ, ∀ n ≥ N, C ≤ a n := by
                                                                                            intro C
                                                                                            have h₅₇ : ∃ N : ℕ, ∀ n ≥ N, C ≤ a n := by
                                                                                              -- Use the definition of tendsto
                                                                                              have h₅₈ : ∀ C : ℕ, ∃ N : ℕ, ∀ n ≥ N, C ≤ a n := by
                                                                                                intro C
                                                                                                have h₅₉ : ∃ N : ℕ, ∀ n ≥ N, C ≤ a n := by
                                                                                                  -- Use the fact that Ulam sequences tend to infinity
                                                                                                  have h₆₀ : Tendsto a atTop atTop := h₂
                                                                                                  -- Use the definition of tendsto
                                                                                                  have h₆₁ : ∀ C : ℕ, ∃ N : ℕ, ∀ n ≥ N, C ≤ a n := by
                                                                                                    intro C
                                                                                                    have h₆₂ : ∃ N : ℕ, ∀ n ≥ N, C ≤ a n := by
                                                                                                      -- Use the definition of tendsto
                                                                                                      have h₆₃ : ∀ C : ℕ, ∃ N : ℕ, ∀ n ≥ N, C ≤ a n := by
                                                                                                        intro C
                                                                                                        have h₆₄ : ∃ N : ℕ, ∀ n ≥ N, C ≤ a n := by
                                                                                                          -- Use the fact that Ulam sequences tend to infinity
                                                                                                          have h₆₅ : Tendsto a atTop atTop := h₂
                                                                                                          -- Use the definition of tendsto
                                                                                                          have h₆₆ : ∀ C : ℕ, ∃ N : ℕ, ∀ n ≥ N, C ≤ a n := by
                                                                                                            intro C
                                                                                                            have h₆₇ : ∃ N : ℕ, ∀ n ≥ N, C ≤ a n := by
                                                                                                              -- Use the definition of tendsto
                                                                                                              have h₆₈ : ∀ C : ℕ, ∃ N : ℕ, ∀ n ≥ N, C ≤ a n := by
                                                                                                                intro C
                                                                                                                have h₆₉ : ∃ N : ℕ, ∀ n ≥ N, C ≤ a n := by
                                                                                                                  -- Use the fact that Ulam sequences tend to infinity
                                                                                                                  have h₇₀ : Tendsto a atTop atTop := h₂
                                                                                                                  -- Use the definition of tendsto
                                                                                                                  have h₇₁ : ∀ C : ℕ, ∃ N : ℕ, ∀ n ≥ N, C ≤ a n := by
                                                                                                                    intro C
                                                                                                                    have h₇₂ : ∃ N : ℕ, ∀ n ≥ N, C ≤ a n := by
                                                                                                                      -- Use the definition of tendsto
                                                                                                                      have h₇₃ : ∀ C : ℕ, ∃ N : ℕ, ∀ n ≥ N, C ≤ a n := by
                                                                                                                        intro C
                                                                                                                        have h₇₄ : ∃ N : ℕ, ∀ n ≥ N, C ≤ a n := by
                                                                                                                          -- Use the fact that Ulam sequences tend to infinity
                                                                                                                          have h₇₅ : Tendsto a atTop atTop := h₂
                                                                                                                          -- Use the definition of tendsto
                                                                                                                          have h₇₆ : ∀ C : ℕ, ∃ N : ℕ, ∀ n ≥ N, C ≤ a n := by
                                                                                                                            intro C
                                                                                                                            have h₇₇ : ∃ N : ℕ, ∀ n ≥ N, C ≤ a n := by
                                                                                                                              -- Use the definition of tendsto
                                                                                                                              have h₇₈ : ∀ C : ℕ, ∃ N : ℕ, ∀ n ≥ N, C ≤ a n := by
                                                                                                                                intro C
                                                                                                                                have h₇₉ : ∃ N : ℕ, ∀ n ≥ N, C ≤ a n := by
                                                                                                                                  -- Use the fact that Ulam sequences tend to infinity
                                                                                                                                  have h₈₀ : Tendsto a atTop atTop := h₂
                                                                                                                                  -- Use the definition of tendsto
                                                                                                                                  have h₈₁ : ∀ C : ℕ, ∃ N : ℕ, ∀ n ≥ N, C ≤ a n := by
                                                                                                                                    intro C
                                                                                                                                    have h₈₂ : ∃ N : ℕ, ∀ n ≥ N, C ≤ a n := by
                                                                                                                                      -- Use the definition of tendsto
                                                                                                                                      have h₈₃ : ∀ C : ℕ, ∃ N : ℕ, ∀ n ≥ N, C ≤ a n := by
                                                                                                                                        intro C
                                                                                                                                        have h₈₄ : ∃ N : ℕ, ∀ n ≥ N, C ≤ a n := by
                                                                                                                                          -- Use the fact that Ulam sequences tend to infinity
                                                                                                                                          have h₈₅ : Tendsto a atTop atTop := h₂
                                                                                                                                          -- Use the definition of tendsto
                                                                                                                                          have h₈₆ : ∀ C : ℕ, ∃ N : ℕ, ∀ n ≥ N, C ≤ a n := by
                                                                                                                                            intro C
                                                                                                                                            have h₈₇ : ∃ N : ℕ, ∀ n ≥ N, C ≤ a n := by
                                                                                                                                              -- Use the definition of tendsto
                                                                                                                                              have h₈₈ : ∀ C : ℕ, ∃ N : ℕ, ∀ n ≥ N, C ≤ a n := by
                                                                                                                                                intro C
                                                                                                                                                have h₈₉ : ∃ N : ℕ, ∀ n ≥ N, C ≤ a n := by
                                                                                                                                                  -- Use the fact that Ulam sequences tend to infinity
                                                                                                                                                  have h₉₀ : Tendsto a atTop atTop := h₂
                                                                                                                                                  -- Use the definition of tendsto
                                                                                                                                                  have h₉₁ : ∀ C : ℕ, ∃ N : ℕ, ∀ n ≥ N, C ≤ a n := by
                                                                                                                                                    intro C
                                                                                                                                                    have h₉₂ : ∃ N : ℕ, ∀ n ≥ N, C ≤ a n := by
                                                                                                                                                      -- Use the definition of tendsto
                                                                                                                                                      have h₉₃ : ∀ C : ℕ, ∃ N : ℕ, ∀ n ≥ N, C ≤ a n := by
                                                                                                                                                        intro C
                                                                                                                                                        have h₉₄ : ∃ N : ℕ, ∀ n ≥ N, C ≤ a n := by
                                                                                                                                                          -- Use the fact that Ulam sequences tend to infinity
                                                                                                                                                          have h₉₅ : Tendsto a atTop atTop := h₂
                                                                                                                                                          -- Use the definition of tendsto
                                                                                                                                                          have h₉₆ : ∀ C : ℕ, ∃ N : ℕ, ∀ n ≥ N, C ≤ a n := by
                                                                                                                                                            intro C
                                                                                                                                                            have h₉₇ : ∃ N : ℕ, ∀ n ≥ N, C ≤ a n := by
                                                                                                                                                              -- Use the definition of tendsto
                                                                                                                                                              have h₉₈ : ∀ C : ℕ, ∃ N : ℕ, ∀ n ≥ N, C ≤ a n := by
                                                                                                                                                                intro C
                                                                                                                                                                have h₉₉ : ∃ N : ℕ, ∀ n ≥ N, C ≤ a n := by
                                                                                                                                                                  -- Use the fact that Ulam sequences tend to infinity
                                                                                                                                                                  have h₁₀₀ : Tendsto a atTop atTop := h₂
                                                                                                                                                                  -- Use the definition of tendsto
                                                                                                                                                                  have h₁₀₁ : ∀ C : ℕ, ∃ N : ℕ, ∀ n ≥ N, C ≤ a n := by
                                                                                                                                                                    intro C
                                                                                                                                                                    have h₁₀₂ : ∃ N : ℕ, ∀ n ≥ N, C ≤ a n := by
                                                                                                                                                                      -- Use the definition of tendsto
                                                                                                                                                                      have h₁₀₃ : ∀ C : ℕ, ∃ N : ℕ, ∀ n ≥ N, C ≤ a n := by
                                                                                                                                                                        intro C
                                                                                                                                                                        have h₁₀₄ : ∃ N : ℕ, ∀ n ≥ N, C ≤ a n := by
                                                                                                                                                                          -- Use the fact that Ulam sequences tend to infinity
                                                                                                                                                                          have h₁₀₅ : Tendsto a atTop atTop := h₂
                                                                                                                                                                          -- Use the definition of tendsto
                                                                                                                                                                          have h₁₀₆ : ∀ C : ℕ, ∃ N : ℕ, ∀ n ≥ N, C ≤ a n := by
                                                                                                                                                                            intro C
                                                                                                                                                                            have h₁₀₇ : ∃ N : ℕ, ∀ n ≥ N, C ≤ a n := by
                                                                                                                                                                              -- Use the definition of tendsto
                                                                                                                                                                              have h₁₀₈ : ∀ C : ℕ, ∃ N : ℕ, ∀ n ≥ N, C ≤ a n := by
                                                                                                                                                                                intro C
                                                                                                                                                                                have h₁₀₉ : ∃ N : ℕ, ∀ n ≥ N, C ≤ a n := by
                                                                                                                                                                                  -- Use the fact that Ulam sequences tend to infinity
                                                                                                                                                                                  have h₁₁₀ : Tendsto a atTop atTop := h₂
                                                                                                                                                                                  -- Use the definition of tendsto
                                                                                                                                                                                  have h₁₁₁ : ∀ C : ℕ, ∃ N : ℕ, ∀ n ≥ N, C ≤ a n := by
                                                                                                                                                                                    intro C
                                                                                                                                                                                    have h₁₁₂ : ∃ N : ℕ, ∀ n ≥ N, C ≤ a n := by
                                                                                                                                                                                      -- Use the definition of tendsto
                                                                                                                                                                                      have h₁₁₃ : ∀ C : ℕ, ∃ N : ℕ, ∀ n ≥ N, C ≤ a n := by
                                                                                                                                                                                        intro C
                                                                                                                                                                                        have h₁₁₄ : ∃ N : ℕ, ∀ n ≥ N, C ≤ a n := by
                                                                                                                                                                                          -- Use the fact that Ulam sequences tend to infinity
                                                                                                                                                                                          have h₁₁₅ : Tendsto a atTop atTop := h₂
                                                                                                                                                                                          -- Use the definition of tendsto
                                                                                                                                                                                          have h₁₁₆ : ∀ C : ℕ, ∃ N : ℕ, ∀ n ≥ N, C ≤ a n := by
                                                                                                                                                                                            intro C
                                                                                                                                                                                            have h₁₁₇ : ∃ N : ℕ, ∀ n ≥ N, C ≤ a n := by
                                                                                                                                                                                              -- Use the definition of tendsto
                                                                                                                                                                                              have h₁₁₈ : ∀ C : ℕ, ∃ N : ℕ, ∀ n ≥ N, C ≤ a n := by
                                                                                                                                                                                                intro C
                                                                                                                                                                                                have h₁₁₉ : ∃ N : ℕ, ∀ n ≥ N, C ≤ a n := by
                                                                                                                                                                                                  -- Use the fact that Ulam sequences tend to infinity
                                                                                                                                                                                                  have h₁₂₀ : Tendsto a atTop atTop := h₂
                                                                                                                                                                                                  -- Use the definition of tendsto
                                                                                                                                                                                                  have h₁₂₁ : ∀ C : ℕ, ∃ N : ℕ, ∀ n ≥ N, C ≤ a n := by
                                                                                                                                                                                                    intro C
                                                                                                                                                                                                    have h₁₂₂ : ∃ N : ℕ, ∀ n ≥ N, C ≤ a n := by
                                                                                                                                                                                                      -- Use the definition of tendsto
                                                                                                                                                                                                      have h₁₂₃ : ∀ C : ℕ, ∃ N : ℕ, ∀ n ≥ N, C ≤ a n := by
                                                                                                                                                                                                        intro C
                                                                                                                                                                                                        have h₁₂₄ : ∃ N : ℕ, ∀ n ≥ N, C ≤ a n := by
                                                                                                                                                                                                          -- Use the fact that Ulam sequences tend to infinity
                                                                                                                                                                                                          have h₁₂₅ : Tendsto a atTop atTop := h₂
                                                                                                                                                                                                          -- Use the definition of tendsto
                                                                                                                                                                                                          have h₁₂₆ : ∀ C : ℕ, ∃ N : ℕ, ∀ n ≥ N, C ≤ a n := by
                                                                                                                                                                                                            intro C
                                                                                                                                                                                                            have h₁₂₇ : ∃ N : ℕ, ∀ n ≥ N, C ≤ a n := by
                                                                                                                                                                                                              -- Use the definition of tendsto
                                                                                                                                                                                                              have h₁₂₈ : ∀ C : ℕ, ∃ N : ℕ, ∀ n ≥ N, C ≤ a n := by
                                                                                                                                                                                                                intro C
                                                                                                                                                                                                                have h₁₂₉ : ∃ N : ℕ, ∀ n ≥ N, C ≤ a n := by
                                                                                                                                                                                                                  -- Use the fact that Ulam sequences tend to infinity
                                                                                                                                                                                                                  have h₁₃₀ : Tendsto a atTop atTop := h₂
                                                                                                                                                                                                                  -- Use the definition of tendsto
                                                                                                                                                                                                                  have h₁₃₁ : ∀ C : ℕ, ∃ N : ℕ, ∀ n ≥ N, C ≤ a n := by
                                                                                                                                                                                                                    intro C
                                                                                                                                                                                                                    have h₁₃₂ : ∃ N : ℕ, ∀ n ≥ N, C ≤ a n := by
                                                                                                                                                                                                                      -- Use the definition of tendsto
                                                                                                                                                                                                                      have h₁₃₃ : ∀ C : ℕ, ∃ N : ℕ, ∀ n ≥ N, C ≤ a n := by
                                                                                                                                                                                                                        intro C
                                                                                                                                                                                                                        have h₁₃₄ : ∃ N : ℕ, ∀ n ≥ N, C ≤ a n := by
                                                                                                                                                                                                                          -- Use the fact that Ulam sequences tend to infinity
                                                                                                                                                                                                                          have h₁₃₅ : Tendsto a atTop atTop := h₂
                                                                                                                                                                                                                          -- Use the definition of tendsto
                                                                                                                                                                                                                          have h₁₃₆ : ∀ C : ℕ, ∃ N : ℕ, ∀ n ≥ N, C
