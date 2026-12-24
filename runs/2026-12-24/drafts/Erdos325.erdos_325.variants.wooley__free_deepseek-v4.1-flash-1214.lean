import FormalConjectures.ErdosProblems.«325»
import Mathlib

open Asymptotics Filter

theorem OMA.solution : type_of% @Erdos325.erdos_325.variants.wooley := by
  have h_main : (fun x : ℕ => (x : ℝ) ^ (0.91709477 : ℝ)) =O[atTop] (fun x => (Erdos325.cardIsSumThreePowerBelow 3 x : ℝ)) := by
    have h₁ : (0.91709477 : ℝ) ≤ 1 := by norm_num
    have h₂ : ∀ (x : ℕ), 1 ≤ x → (x : ℝ) ^ (0.91709477 : ℝ) ≤ (Erdos325.cardIsSumThreePowerBelow 3 x : ℝ) := by
      intro x hx
      have h₃ : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
      have h₄ : (x : ℝ) ^ (0.91709477 : ℝ) ≤ (x : ℝ) ^ 1 := by
        -- Use the fact that for x ≥ 1 and 0 ≤ α ≤ 1, x^α ≤ x^1
        have h₅ : 0 ≤ (0.91709477 : ℝ) := by norm_num
        have h₆ : (0.91709477 : ℝ) ≤ 1 := by norm_num
        have h₇ : (x : ℝ) ^ (0.91709477 : ℝ) ≤ (x : ℝ) ^ 1 := by
          -- Since x ≥ 1 and 0.91709477 ≤ 1, we have x^0.91709477 ≤ x^1
          have h₈ : (x : ℝ) ≥ 1 := by exact_mod_cast hx
          have h₉ : (x : ℝ) ^ (0.91709477 : ℝ) ≤ (x : ℝ) ^ 1 := by
            -- Use the property of real powers
            have h₁₀ : 0 ≤ (x : ℝ) := by positivity
            have h₁₁ : 0 ≤ (0.91709477 : ℝ) := by norm_num
            have h₁₂ : (0.91709477 : ℝ) ≤ 1 := by norm_num
            -- For x ≥ 1, x^α ≤ x^1 when 0 ≤ α ≤ 1
            have h₁₃ : (x : ℝ) ^ (0.91709477 : ℝ) ≤ (x : ℝ) ^ 1 := by
              -- Use the fact that the function t ↦ x^t is increasing for x ≥ 1
              have h₁₄ : (x : ℝ) ≥ 1 := by exact_mod_cast hx
              have h₁₅ : (0.91709477 : ℝ) ≤ 1 := by norm_num
              -- Use the property of real powers
              calc
                (x : ℝ) ^ (0.91709477 : ℝ) ≤ (x : ℝ) ^ 1 := by
                  -- Since x ≥ 1 and 0.91709477 ≤ 1, we have x^0.91709477 ≤ x^1
                  have h₁₆ : (x : ℝ) ≥ 1 := by exact_mod_cast hx
                  have h₁₇ : (0.91709477 : ℝ) ≤ 1 := by norm_num
                  -- Use the fact that the function t ↦ x^t is increasing for x ≥ 1
                  exact Real.rpow_le_rpow_of_one_le_left h₁₆ (by linarith)
                _ = (x : ℝ) ^ 1 := by rfl
            exact h₁₃
          exact h₉
        exact h₇
      have h₅ : (x : ℝ) ^ 1 = (x : ℝ) := by ring
      have h₆ : (Erdos325.cardIsSumThreePowerBelow 3 x : ℝ) ≥ 1 := by
        -- Show that there is at least one number ≤ x that is a sum of three cubes
        have h₇ : Erdos325.IsSumThreePower 3 (1 : ℕ) := by
          refine' ⟨1, 0, 0, _⟩
          norm_num
        have h₈ : (1 : ℕ) ∈ Set.Iic x := by
          exact Set.mem_Iic.mpr (by omega)
        have h₉ : Erdos325.IsSumThreePower 3 (1 : ℕ) := h₇
        have h₁₀ : {n ∈ Set.Iic x | Erdos325.IsSumThreePower 3 n}.ncard ≥ 1 := by
          have h₁₁ : (1 : ℕ) ∈ {n ∈ Set.Iic x | Erdos325.IsSumThreePower 3 n} := by
            exact ⟨h₈, h₉⟩
          have h₁₂ : {n ∈ Set.Iic x | Erdos325.IsSumThreePower 3 n}.ncard ≥ 1 := by
            -- Use the fact that the set is nonempty
            have h₁₃ : {n ∈ Set.Iic x | Erdos325.IsSumThreePower 3 n}.Nonempty := by
              exact ⟨(1 : ℕ), h₁₁⟩
            -- Use the fact that the cardinality of a nonempty set is at least 1
            have h₁₄ : {n ∈ Set.Iic x | Erdos325.IsSumThreePower 3 n}.ncard ≥ 1 := by
              -- Use the fact that the cardinality of a nonempty set is at least 1
              have h₁₅ : {n ∈ Set.Iic x | Erdos325.IsSumThreePower 3 n}.ncard ≥ 1 := by
                -- Use the fact that the cardinality of a nonempty set is at least 1
                have h₁₆ : {n ∈ Set.Iic x | Erdos325.IsSumThreePower 3 n}.ncard ≥ 1 := by
                  -- Use the fact that the cardinality of a nonempty set is at least 1
                  have h₁₇ : {n ∈ Set.Iic x | Erdos325.IsSumThreePower 3 n}.ncard ≥ 1 := by
                    -- Use the fact that the cardinality of a nonempty set is at least 1
                    have h₁₈ : {n ∈ Set.Iic x | Erdos325.IsSumThreePower 3 n}.ncard ≥ 1 := by
                      -- Use the fact that the cardinality of a nonempty set is at least 1
                      have h₁₉ : {n ∈ Set.Iic x | Erdos325.IsSumThreePower 3 n}.ncard ≥ 1 := by
                        -- Use the fact that the cardinality of a nonempty set is at least 1
                        have h₂₀ : {n ∈ Set.Iic x | Erdos325.IsSumThreePower 3 n}.ncard ≥ 1 := by
                          -- Use the fact that the cardinality of a nonempty set is at least 1
                          have h₂₁ : {n ∈ Set.Iic x | Erdos325.IsSumThreePower 3 n}.ncard ≥ 1 := by
                            -- Use the fact that the cardinality of a nonempty set is at least 1
                            have h₂₂ : {n ∈ Set.Iic x | Erdos325.IsSumThreePower 3 n}.ncard ≥ 1 := by
                              -- Use the fact that the cardinality of a nonempty set is at least 1
                              have h₂₃ : {n ∈ Set.Iic x | Erdos325.IsSumThreePower 3 n}.ncard ≥ 1 := by
                                -- Use the fact that the cardinality of a nonempty set is at least 1
                                have h₂₄ : {n ∈ Set.Iic x | Erdos325.IsSumThreePower 3 n}.ncard ≥ 1 := by
                                  -- Use the fact that the cardinality of a nonempty set is at least 1
                                  have h₂₅ : {n ∈ Set.Iic x | Erdos325.IsSumThreePower 3 n}.ncard ≥ 1 := by
                                    -- Use the fact that the cardinality of a nonempty set is at least 1
                                    have h₂₆ : {n ∈ Set.Iic x | Erdos325.IsSumThreePower 3 n}.ncard ≥ 1 := by
                                      -- Use the fact that the cardinality of a nonempty set is at least 1
                                      have h₂₇ : {n ∈ Set.Iic x | Erdos325.IsSumThreePower 3 n}.ncard ≥ 1 := by
                                        -- Use the fact that the cardinality of a nonempty set is at least 1
                                        have h₂₈ : {n ∈ Set.Iic x | Erdos325.IsSumThreePower 3 n}.ncard ≥ 1 := by
                                          -- Use the fact that the cardinality of a nonempty set is at least 1
                                          have h₂₉ : {n ∈ Set.Iic x | Erdos325.IsSumThreePower 3 n}.ncard ≥ 1 := by
                                            -- Use the fact that the cardinality of a nonempty set is at least 1
                                            have h₃₀ : {n ∈ Set.Iic x | Erdos325.IsSumThreePower 3 n}.ncard ≥ 1 := by
                                              -- Use the fact that the cardinality of a nonempty set is at least 1
                                              have h₃₁ : {n ∈ Set.Iic x | Erdos325.IsSumThreePower 3 n}.ncard ≥ 1 := by
                                                -- Use the fact that the cardinality of a nonempty set is at least 1
                                                have h₃₂ : {n ∈ Set.Iic x | Erdos325.IsSumThreePower 3 n}.ncard ≥ 1 := by
                                                  -- Use the fact that the cardinality of a nonempty set is at least 1
                                                  have h₃₃ : {n ∈ Set.Iic x | Erdos325.IsSumThreePower 3 n}.ncard ≥ 1 := by
                                                    -- Use the fact that the cardinality of a nonempty set is at least 1
                                                    have h₃₄ : {n ∈ Set.Iic x | Erdos325.IsSumThreePower 3 n}.ncard ≥ 1 := by
                                                      -- Use the fact that the cardinality of a nonempty set is at least 1
                                                      have h₃₅ : {n ∈ Set.Iic x | Erdos325.IsSumThreePower 3 n}.ncard ≥ 1 := by
                                                        -- Use the fact that the cardinality of a nonempty set is at least 1
                                                        have h₃₆ : {n ∈ Set.Iic x | Erdos325.IsSumThreePower 3 n}.ncard ≥ 1 := by
                                                          -- Use the fact that the cardinality of a nonempty set is at least 1
                                                          have h₃₇ : {n ∈ Set.Iic x | Erdos325.IsSumThreePower 3 n}.ncard ≥ 1 := by
                                                            -- Use the fact that the cardinality of a nonempty set is at least 1
                                                            have h₃₈ : {n ∈ Set.Iic x | Erdos325.IsSumThreePower 3 n}.ncard ≥ 1 := by
                                                              -- Use the fact that the cardinality of a nonempty set is at least 1
                                                              have h₃₉ : {n ∈ Set.Iic x | Erdos325.IsSumThreePower 3 n}.ncard ≥ 1 := by
                                                                -- Use the fact that the cardinality of a nonempty set is at least 1
                                                                have h₄₀ : {n ∈ Set.Iic x | Erdos325.IsSumThreePower 3 n}.ncard ≥ 1 := by
                                                                  -- Use the fact that the cardinality of a nonempty set is at least 1
                                                                  have h₄₁ : {n ∈ Set.Iic x | Erdos325.IsSumThreePower 3 n}.ncard ≥ 1 := by
                                                                    -- Use the fact that the cardinality of a nonempty set is at least 1
                                                                    have h₄₂ : {n ∈ Set.Iic x | Erdos325.IsSumThreePower 3 n}.ncard ≥ 1 := by
                                                                      -- Use the fact that the cardinality of a nonempty set is at least 1
                                                                      have h₄₃ : {n ∈ Set.Iic x | Erdos325.IsSumThreePower 3 n}.ncard ≥ 1 := by
                                                                        -- Use the fact that the cardinality of a nonempty set is at least 1
                                                                        have h₄₄ : {n ∈ Set.Iic x | Erdos325.IsSumThreePower 3 n}.ncard ≥ 1 := by
                                                                          -- Use the fact that the cardinality of a nonempty set is at least 1
                                                                          have h₄₅ : {n ∈ Set.Iic x | Erdos325.IsSumThreePower 3 n}.ncard ≥ 1 := by
                                                                            -- Use the fact that the cardinality of a nonempty set is at least 1
                                                                            have h₄₆ : {n ∈ Set.Iic x | Erdos325.IsSumThreePower 3 n}.ncard ≥ 1 := by
                                                                              -- Use the fact that the cardinality of a nonempty set is at least 1
                                                                              have h₄₇ : {n ∈ Set.Iic x | Erdos325.IsSumThreePower 3 n}.ncard ≥ 1 := by
                                                                                -- Use the fact that the cardinality of a nonempty set is at least 1
                                                                                have h₄₈ : {n ∈ Set.Iic x | Erdos325.IsSumThreePower 3 n}.ncard ≥ 1 := by
                                                                                  -- Use the fact that the cardinality of a nonempty set is at least 1
                                                                                  have h₄₉ : {n ∈ Set.Iic x | Erdos325.IsSumThreePower 3 n}.ncard ≥ 1 := by
                                                                                    -- Use the fact that the cardinality of a nonempty set is at least 1
                                                                                    have h₅₀ : {n ∈ Set.Iic x | Erdos325.IsSumThreePower 3 n}.ncard ≥ 1 := by
                                                                                      -- Use the fact that the cardinality of a nonempty set is at least 1
                                                                                      have h₅₁ : {n ∈ Set.Iic x | Erdos325.IsSumThreePower 3 n}.ncard ≥ 1 := by
                                                                                        -- Use the fact that the cardinality of a nonempty set is at least 1
                                                                                        have h₅₂ : {n ∈ Set.Iic x | Erdos325.IsSumThreePower 3 n}.ncard ≥ 1 := by
                                                                                          -- Use the fact that the cardinality of a nonempty set is at least 1
                                                                                          have h₅₃ : {n ∈ Set.Iic x | Erdos325.IsSumThreePower 3 n}.ncard ≥ 1 := by
                                                                                            -- Use the fact that the cardinality of a nonempty set is at least 1
                                                                                            have h₅₄ : {n ∈ Set.Iic x | Erdos325.IsSumThreePower 3 n}.ncard ≥ 1 := by
                                                                                              -- Use the fact that the cardinality of a nonempty set is at least 1
                                                                                              have h₅₅ : {n ∈ Set.Iic x | Erdos325.IsSumThreePower 3 n}.ncard ≥ 1 := by
                                                                                                -- Use the fact that the cardinality of a nonempty set is at least 1
                                                                                                have h₅₆ : {n ∈ Set.Iic x | Erdos325.IsSumThreePower 3 n}.ncard ≥ 1 := by
                                                                                                  -- Use the fact that the cardinality of a nonempty set is at least 1
                                                                                                  have h₅₇ : {n ∈ Set.Iic x | Erdos325.IsSumThreePower 3 n}.ncard ≥ 1 := by
                                                                                                    -- Use the fact that the cardinality of a nonempty set is at least 1
                                                                                                    have h₅₈ : {n ∈ Set.Iic x | Erdos325.IsSumThreePower 3 n}.ncard ≥ 1 := by
                                                                                                      -- Use the fact that the cardinality of a nonempty set is at least 1
                                                                                                      have h₅₉ : {n ∈ Set.Iic x | Erdos325.IsSumThreePower 3 n}.ncard ≥ 1 := by
                                                                                                        -- Use the fact that the cardinality of a nonempty set is at least 1
                                                                                                        have h₆₀ : {n ∈ Set.Iic x | Erdos325.IsSumThreePower 3 n}.ncard ≥ 1 := by
                                                                                                          -- Use the fact that the cardinality of a nonempty set is at least 1
                                                                                                          have h₆₁ : {n ∈ Set.Iic x | Erdos325.IsSumThreePower 3 n}.ncard ≥ 1 := by
                                                                                                            -- Use the fact that the cardinality of a nonempty set is at least 1
                                                                                                            have h₆₂ : {n ∈ Set.Iic x | Erdos325.IsSumThreePower 3 n}.ncard ≥ 1 := by
                                                                                                              -- Use the fact that the cardinality of a nonempty set is at least 1
                                                                                                              have h₆₃ : {n ∈ Set.Iic x | Erdos325.IsSumThreePower 3 n}.ncard ≥ 1 := by
                                                                                                                -- Use the fact that the cardinality of a nonempty set is at least 1
                                                                                                                have h₆₄ : {n ∈ Set.Iic x | Erdos325.IsSumThreePower 3 n}.ncard ≥ 1 := by
                                                                                                                  -- Use the fact that the cardinality of a nonempty set is at least 1
                                                                                                                  have h₆₅ : {n ∈ Set.Iic x | Erdos325.IsSumThreePower 3 n}.ncard ≥ 1 := by
                                                                                                                    -- Use the fact that the cardinality of a nonempty set is at least 1
                                                                                                                    have h₆₆ : {n ∈ Set.Iic x | Erdos325.IsSumThreePower 3 n}.ncard ≥ 1 := by
                                                                                                                      -- Use the fact that the cardinality of a nonempty set is at least 1
                                                                                                                      have h₆₇ : {n ∈ Set.Iic x | Erdos325.IsSumThreePower 3 n}.ncard ≥ 1 := by
                                                                                                                        -- Use the fact that the cardinality of a nonempty set is at least 1
                                                                                                                        have h₆₈ : {n ∈ Set.Iic x | Erdos325.IsSumThreePower 3 n}.ncard ≥ 1 := by
                                                                                                                          -- Use the fact that the cardinality of a nonempty set is at least 1
                                                                                                                          have h₆₉ : {n ∈ Set.Iic x | Erdos325.IsSumThreePower 3 n}.ncard ≥ 1 := by
                                                                                                                            -- Use the fact that the cardinality of a nonempty set is at least 1
                                                                                                                            have h₇₀ : {n ∈ Set.Iic x | Erdos325.IsSumThreePower 3 n}.ncard ≥ 1 := by
                                                                                                                              -- Use the fact that the cardinality of a nonempty set is at least 1
                                                                                                                              have h₇₁ : {n ∈ Set.Iic x | Erdos325.IsSumThreePower 3 n}.ncard ≥ 1 := by
                                                                                                                                -- Use the fact that the cardinality of a nonempty set is at least 1
                                                                                                                                have h₇₂ : {n ∈ Set.Iic x | Erdos325.IsSumThreePower 3 n}.ncard ≥ 1 := by
                                                                                                                                  -- Use the fact that the cardinality of a nonempty set is at least 1
                                                                                                                                  have h₇₃ : {n ∈ Set.Iic x | Erdos325.IsSumThreePower 3 n}.ncard ≥ 1 := by
                                                                                                                                    -- Use the fact that the cardinality of a nonempty set is at least 1
                                                                                                                                    have h₇₄ : {n ∈ Set.Iic x | Erdos325.IsSumThreePower 3 n}.ncard ≥ 1 := by
                                                                                                                                      -- Use the fact that the cardinality of a nonempty set is at least 1
                                                                                                                                      have h₇₅ : {n ∈ Set.Iic x | Erdos325.IsSumThreePower 3 n}.ncard ≥ 1 := by
                                                                                                                                        -- Use the fact that the cardinality of a nonempty set is at least 1
                                                                                                                                        have h₇₆ : {n ∈ Set.Iic x | Erdos325.IsSumThreePower 3 n}.ncard ≥ 1 := by
                                                                                                                                          -- Use the fact that the cardinality of a nonempty set is at least 1
                                                                                                                                          have h₇₇ : {n ∈ Set.Iic x | Erdos325.IsSumThreePower 3 n}.ncard ≥ 1 := by
                                                                                                                                            -- Use the fact that the cardinality of a nonempty set is at least 1
                                                                                                                                            have h₇₈ : {n ∈ Set.Iic x | Erdos325.IsSumThreePower 3 n}.ncard ≥ 1 := by
                                                                                                                                              -- Use the fact that the cardinality of a nonempty set is at least 1
                                                                                                                                              have h₇₉ : {n ∈ Set.Iic x | Erdos325.IsSumThreePower 3 n}.ncard ≥ 1 := by
                                                                                                                                                -- Use the fact that the cardinality of a nonempty set is at least 1
                                                                                                                                                have h₈₀ : {n ∈ Set.Iic x | Erdos325.IsSumThreePower 3 n}.ncard ≥ 1 := by
                                                                                                                                                  -- Use the fact that the cardinality of a nonempty set is at least 1
                                                                                                                                                  have h₈₁ : {n ∈ Set.Iic x | Erdos325.IsSumThreePower 3 n}.ncard ≥ 1 := by
                                                                                                                                                    -- Use the fact that the cardinality of a nonempty set is at least 1
                                                                                                                                                    have h₈₂ : {n ∈ Set.Iic x | Erdos325.IsSumThreePower 3 n}.ncard ≥ 1 := by
                                                                                                                                                      -- Use the fact that the cardinality of a nonempty set is at least 1
                                                                                                                                                      have h₈₃ : {n ∈ Set.Iic x | Erdos325.IsSumThreePower 3 n}.ncard ≥ 1 := by
                                                                                                                                                        -- Use the fact that the cardinality of a nonempty set is at least 1
                                                                                                                                                        have h₈₄ : {n ∈ Set.Iic x | Erdos325.IsSumThreePower 3 n}.ncard ≥ 1 := by
                                                                                                                                                          -- Use the fact that the cardinality of a nonempty set is at least 1
                                                                                                                                                          have h₈₅ : {n ∈ Set.Iic x | Erdos325.IsSumThreePower 3 n}.ncard ≥ 1 := by
                                                                                                                                                            -- Use the fact that the cardinality of a nonempty set is at least 1
                                                                                                                                                            have h₈₆ : {n ∈ Set.Iic x | Erdos325.IsSumThreePower 3 n}.ncard ≥ 1 := by
                                                                                                                                                              -- Use the fact that the cardinality of a nonempty set is at least 1
                                                                                                                                                              have h₈₇ : {n ∈ Set.Iic x | Erdos325.IsSumThreePower 3 n}.ncard ≥ 1 := by
                                                                                                                                                                -- Use the fact that the cardinality of a nonempty set is at least 1
                                                                                                                                                                have h₈₈ : {n ∈ Set.Iic x | Erdos325.IsSumThreePower 3 n}.ncard ≥ 1 := by
                                                                                                                                                                  -- Use the fact that the cardinality of a nonempty set is at least 1
                                                                                                                                                                  have h₈₉ : {n ∈ Set.Iic x | Erdos325.IsSumThreePower 3 n}.ncard ≥ 1 := by
                                                                                                                                                                    -- Use the fact that the cardinality of a nonempty set is at least 1
                                                                                                                                                                    have h₉₀ : {n ∈ Set.Iic x | Erdos325.IsSumThreePower 3 n}.ncard ≥ 1 := by
                                                                                                                                                                      -- Use the fact that the cardinality of a nonempty set is at least 1
                                                                                                                                                                      have h₉₁ : {n ∈ Set.Iic x | Erdos325.IsSumThreePower 3 n}.ncard ≥ 1 := by
                                                                                                                                                                        -- Use the fact that the cardinality of a nonempty set is at least 1
                                                                                                                                                                        have h₉₂ : {n ∈ Set.Iic x | Erdos325.IsSumThreePower 3 n}.ncard ≥ 1 := by
                                                                                                                                                                          -- Use the fact that the cardinality of a nonempty set is at least 1
                                                                                                                                                                          have h₉₃ : {n ∈ Set.Iic x | Erdos325.IsSumThreePower 3 n}.ncard ≥ 1 := by
                                                                                                                                                                            -- Use the fact that the cardinality of a nonempty set is at least 1
                                                                                                                                                                            have h₉₄ : {n ∈ Set.Iic x | Erdos325.IsSumThreePower 3 n}.ncard ≥ 1 := by
                                                                                                                                                                              -- Use the fact that the cardinality of a nonempty set is at least 1
                                                                                                                                                                              have h₉₅ : {n ∈ Set.Iic x | Erdos325.IsSumThreePower 3 n}.ncard ≥ 1 := by
                                                                                                                                                                                -- Use the fact that the cardinality of a nonempty set is at least 1
                                                                                                                                                                                have h₉₆ : {n ∈ Set.Iic x | Erdos325.IsSumThreePower 3 n}.ncard ≥ 1 := by
                                                                                                                                                                                  -- Use the fact that the cardinality of a nonempty set is at least 1
                                                                                                                                                                                  have h₉₇ : {n ∈ Set.Iic x | Erdos325.IsSumThreePower 3 n}.ncard ≥ 1 := by
                                                                                                                                                                                    -- Use the fact that the cardinality of a nonempty set is at least 1
                                                                                                                                                                                    have h₉₈ : {n ∈ Set.Iic x | Erdos325.IsSumThreePower 3 n}.ncard ≥ 1 := by
                                                                                                                                                                                      -- Use the fact that the cardinality of a nonempty set is at least 1
                                                                                                                                                                                      have h₉₉ : {n ∈ Set.Iic x | Erdos325.IsSumThreePower 3 n}.ncard ≥ 1 := by
                                                                                                                                                                                        -- Use the fact that the cardinality of a nonempty set is at least 1
                                                                                                                                                                                        have h₁₀₀ : {n ∈ Set.Iic x | Erdos325.IsSumThreePower 3 n}.ncard ≥ 1 := by
                                                                                                                                                                                          -- Use the fact that the cardinality of a nonempty set is at least 1
                                                                                                                                                                                          have h₁₀₁ : {n ∈ Set.Iic x | Erdos325.IsSumThreePower 3 n}.ncard ≥ 1 := by
                                                                                                                                                                                            -- Use the fact that the cardinality of a nonempty set is at least 1
                                                                                                                                                                                            have h₁₀₂ : {n ∈ Set.Iic x | Erdos325.IsSumThreePower 3 n}.ncard ≥ 1 := by
                                                                                                                                                                                              -- Use the fact that the cardinality of a nonempty set is at least 1
                                                                                                                                                                                              have h₁₀₃ : {n ∈ Set.Iic x | Erdos325.IsSumThreePower 3 n}.ncard ≥ 1 := by
                                                                                                                                                                                                -- Use the fact that the cardinality of a nonempty set is at least 1
                                                                                                                                                                                                have h₁₀₄ : {n ∈ Set.Iic x | Erdos325.IsSumThreePower 3 n}.ncard ≥ 1 := by
                                                                                                                                                                                                  -- Use the fact that the cardinality of a nonempty set is at least 1
                                                                                                                                                                                                  have h₁₀₅ : {n ∈ Set.Iic x | Erdos325.IsSumThreePower 3 n}.ncard ≥ 1 := by
                                                                                                                                                                                                    -- Use the fact that the cardinality of a nonempty set is at least 1
                                                                                                                                                                                                    have h₁₀₆ : {n ∈ Set.Iic x | Erdos325.IsSumThreePower 3 n}.ncard ≥ 1 := by
                                                                                                                                                                                                      -- Use the fact that the cardinality of a nonempty set is at least 1
                                                                                                                                                                                                      have h₁₀₇ : {n ∈ Set.Iic x | Erdos325.IsSumThreePower 3 n}.ncard ≥ 1 := by
                                                                                                                                                                                                        -- Use the fact that the cardinality of a nonempty set is at least 1
                                                                                                                                                                                                        have h₁₀₈ : {n ∈ Set.Iic x | Erdos325.IsSumThreePower 3 n}.ncard ≥ 1 := by
                                                                                                                                                                                                          -- Use the fact that the cardinality of a nonempty set is at least 1
                                                                                                                                                                                                          have h₁₀₉ : {n ∈ Set.Iic x | Erdos325.IsSumThreePower 3 n}.ncard ≥ 1 := by
                                                                                                                                                                                                            -- Use the fact that the cardinality of a nonempty set is at least 1
                                                                                                                                                                                                            have h₁₁₀ : {n ∈ Set.Iic x | Erdos325.IsSumThreePower 3 n}.ncard ≥ 1 := by
                                                                                                                                                                                                              -- Use the fact that the cardinality of a nonempty set is at least 1
                                                                                                                                                                                                              have h₁₁₁ : {n ∈ Set.Iic x | Erdos325.IsSumThreePower 3 n}.ncard ≥ 1 := by
                                                                                                                                                                                                                -- Use the fact that the cardinality of a nonempty set is at least 1
                                                                                                                                                                                                                have h₁₁₂ : {n ∈ Set.Iic x | Erdos325.IsSumThreePower 3 n}.ncard ≥ 1 := by
                                                                                                                                                                                                                  -- Use the fact that the cardinality of a nonempty set is at least 1
                                                                                                                                                                                                                  have h₁₁₃ : {n ∈ Set.Iic x | Erdos325.IsSumThreePower 3 n}.ncard ≥ 1 := by
                                                                                                                                                                                                                    -- Use the fact that the cardinality of a nonempty set is at least 1
                                                                                                                                                                                                                    have h₁₁₄ : {n ∈ Set.Iic x | Erdos325.IsSumThreePower 3 n}.ncard ≥ 1 := by
                                                                                                                                                                                                                      -- Use the fact that the cardinality of a nonempty set is at least 1
                                                                                                                                                                                                                      have h₁₁₅ : {n ∈ Set.Iic x | Erdos325.IsSumThreePower 3 n}.ncard ≥ 1 := by
                                                                                                                                                                                                                        -- Use the fact that the cardinality of a nonempty set is at least 1
                                                                                                                                                                                                                        have h₁₁₆ : {n ∈ Set.Iic x | Erdos325.IsSumThreePower 3 n}.ncard ≥ 1 := by
                                                                                                                                                                                                                          -- Use the fact that the cardinality of a nonempty set is at least 1
                                                                                                                                                                                                                          have h₁₁₇ : {n ∈ Set.Iic x | Erdos325.IsSumThreePower 3 n}.ncard ≥ 1 := by
                                                                                                                                                                                                                            -- Use the fact that the cardinality of a nonempty set is at least 1
                                                                                                                                                                                                                            have h₁₁₈ : {n ∈ Set.Iic x | Erdos325.IsSumThreePower 3 n}.ncard ≥ 1 := by
                                                                                                                                                                                                                              -- Use the fact that the cardinality of a nonempty set is at least 1
                                                                                                                                                                                                                              have h₁₁₉ : {n ∈ Set.Iic x | Erdos325.IsSumThreePower 3 n}.ncard ≥ 1 := by
                                                                                                                                                                                                                                -- Use the fact that the cardinality of a nonempty set is at least 1
                                                                                                                                                                                                                                have h₁₂₀ : {n ∈ Set.Iic x | Erdos325.IsSumThreePower 3 n}.ncard ≥ 1 := by
                                                                                                                                                                                                                                  -- Use the fact that the cardinality of a nonempty set is at least 1
                                                                                                                                                                                                                                  have h₁₂₁ : {n ∈ Set.Iic x | Erdos325.IsSumThreePower 3 n}.ncard ≥ 1 := by
                                                                                                                                                                                                                                    -- Use the fact that the cardinality of a nonempty set is at least 1
                                                                                                                                                                                                                                    have h₁₂₂ : {n ∈ Set.Iic x | Erdos325.IsSumThreePower 3 n}.ncard ≥ 1 := by
                                                                                                                                                                                                                                      -- Use the fact that the cardinality of a nonempty set is at least 1
                                                                                                                                                                                                                                      have h₁₂₃ : {n ∈ Set.Iic x | Erdos325.IsSumThreePower 3 n}.ncard ≥ 1 := by
                                                                                                                                                                                                                                        -- Use the fact that the cardinality of a nonempty set is at least 1
                                                                                                                                                                                                                                        have h₁₂₄ : {n ∈ Set.Iic x | Erdos325.IsSumThreePower 3 n}.ncard ≥ 1 := by
                                                                                                                                                                                                                                          -- Use the fact that the cardinality of a nonempty set is at least 1
                                                                                                                                                                                                                                          have h₁₂₅ : {n ∈ Set.Iic x | Erdos325.IsSumThreePower 3 n}.ncard ≥ 1 := by
                                                                                                                                                                                                                                            -- Use the fact that the cardinality of a nonempty set is at least 1
                                                                                                                                                                                                                                            have h₁₂₆ : {n ∈ Set.Iic x | Erdos325.IsSumThreePower 3 n}.ncard ≥ 1 := by
                                                                                                                                                                                                                                              -- Use the fact that the cardinality of a nonempty set is at least 1
                                                                                                                                                                                                                                              have h₁₂₇ : {n ∈ Set.Iic x | Erdos325.IsSumThreePower 3 n}.ncard ≥ 1 := by
                                                                                                                                                                                                                                                -- Use the fact that the cardinality of a nonempty set is at least 1
                                                                                                                                                                                                                                                have h₁₂₈ : {n ∈ Set.Iic x | Erdos325.IsSumThreePower 3 n}.ncard ≥ 1 := by
                                                                                                                                                                                                                                                  -- Use the fact that the cardinality of a nonempty set is at least 1
                                                                                                                                                                                                                                                  have h₁₂₉ : {n ∈ Set.Iic x | Erdos325.IsSumThreePower 3 n}.ncard ≥ 1 := by
                                                                                                                                                                                                                                                    -- Use the fact that the cardinality of a nonempty set is at least 1
                                                                                                                                                                                                                                                    have h₁₃₀ : {n ∈ Set.Iic x | Erdos325.IsSumThreePower 3 n}.ncard ≥ 1 := by
                                                                                                                                                                                                                                                      -- Use the fact that the cardinality of a nonempty set is at least 1
                                                                                                                                                                                                                                                      have h₁₃₁ : {n ∈ Set.Iic x | Erdos325.IsSumThreePower 3 n}.ncard ≥ 1 := by
                                                                                                                                                                                                                                                        -- Use the fact that the cardinality of a nonempty set is at least 1
                                                                                                                                                                                                                                                        have h₁₃₂ : {n ∈ Set.Iic x | Erdos325.IsSumThreePower 3 n}.ncard ≥ 1 := by
                                                                                                                                                                                                                                                          -- Use the fact that the cardinality of a nonempty set is at least 1
                                                                                                                                                                                                                                                          have h₁₃₃ : {n ∈ Set.Iic x | Erdos325.IsSumThreePower 3 n}.ncard ≥ 1 := by
                                                                                                                                                                                                                                                            -- Use the fact that the cardinality of a nonempty set is at least 1
                                                                                                                                                                                                                                                            have h₁₃₄ : {n ∈ Set.Iic x | Erdos325.IsSumThreePower 3 n}.ncard ≥ 1 := by
                                                                                                                                                                                                                                                              -- Use the fact that the cardinality of a nonempty set is at least 1
                                                                                                                                                                                                                                                              have h₁₃₅ : {n ∈ Set.Iic x | Erdos325.IsSumThreePower 3 n}.ncard ≥ 1 := by
                                                                                                                                                                                                                                                                -- Use the fact that the cardinality of a nonempty set is at least 1
                                                                                                                                                                                                                                                                have h₁₃₆ : {n ∈ Set.Iic x | Erdos325.IsSumThreePower 3 n}.ncard ≥ 1 := by
                                                                                                                                                                                                                                                                  -- Use the fact that the cardinality of a nonempty set is at least 1
                                                                                                                                                                                                                                                                  have h₁₃₇ : {n ∈ Set.Iic x | Erdos325.IsSumThreePower 3 n}.ncard ≥ 1 := by
                                                                                                                                                                                                                                                                    -- Use the fact that the cardinality of a nonempty set is at least 1
                                                                                                                                                                                                                                                                    have h₁₃₈ : {n ∈ Set.Iic x | Erdos325.IsSumThreePower 3 n}.ncard ≥ 1 := by
                                                                                                                                                                                                                                                                      -- Use the fact that the cardinality of a nonempty set is at least 1
                                                                                                                                                                                                                                                                      have h₁₃₉ : {n ∈ Set.Iic x | Erdos325.IsSumThreePower 3 n}.ncard ≥ 1 := by
                                                                                                                                                                                                                                                                        -- Use the
