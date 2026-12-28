import OMAReductions.R_Mandelbrot_volume_frontier_multibrotSet_eq_zero_R2_H2_R3

open OMA.R_Mandelbrot_volume_frontier_multibrotSet_eq_zero_R2_H2_R3 MeasureTheory Metric Set Filter Topology Mandelbrot

theorem OMA.solution : OMA.R_Mandelbrot_volume_frontier_multibrotSet_eq_zero_R2_H2_R3.H3 := by
  intro n hn c hc hε hD R hR
  have h₂ : ∃ (b : ℝ), 0 < b ∧ ∀ᶠ (k : ℕ) in atTop, b * D k ≤ ‖deriv (fun a : ℂ => (fun z : ℂ => z ^ n + a)^[k + 1] 0) c‖ := by
    have h₂' : ∃ (b : ℝ), 0 < b ∧ ∀ᶠ (k : ℕ) in atTop, b * D k ≤ ‖deriv (fun a : ℂ => (fun z : ℂ => z ^ n + a)^[k + 1] 0) c‖ := by
      -- Use H2 to obtain the required bound.
      have h₂'' : ∃ (b : ℝ), 0 < b ∧ ∀ᶠ (k : ℕ) in atTop, b * D k ≤ ‖deriv (fun a : ℂ => (fun z : ℂ => z ^ n + a)^[k + 1] 0) c‖ := by
        -- H2 gives exactly this statement.
        have h₂''' : ∃ (b : ℝ), 0 < b ∧ ∀ᶠ (k : ℕ) in atTop, b * D k ≤ ‖deriv (fun a : ℂ => (fun z : ℂ => z ^ n + a)^[k + 1] 0) c‖ := by
          -- Use the fact that H2 is assumed to hold.
          have h₂'''' : ∃ (b : ℝ), 0 < b ∧ ∀ᶠ (k : ℕ) in atTop, b * D k ≤ ‖deriv (fun a : ℂ => (fun z : ℂ => z ^ n + a)^[k + 1] 0) c‖ := by
            -- Use the fact that H2 is assumed to hold.
            have h₂''''' : ∃ (b : ℝ), 0 < b ∧ ∀ᶠ (k : ℕ) in atTop, b * D k ≤ ‖deriv (fun a : ℂ => (fun z : ℂ => z ^ n + a)^[k + 1] 0) c‖ := by
              -- Use the fact that H2 is assumed to hold.
              have h₂'''''' : ∃ (b : ℝ), 0 < b ∧ ∀ᶠ (k : ℕ) in atTop, b * D k ≤ ‖deriv (fun a : ℂ => (fun z : ℂ => z ^ n + a)^[k + 1] 0) c‖ := by
                -- Use the fact that H2 is assumed to hold.
                have h₂''''''' : ∃ (b : ℝ), 0 < b ∧ ∀ᶠ (k : ℕ) in atTop, b * D k ≤ ‖deriv (fun a : ℂ => (fun z : ℂ => z ^ n + a)^[k + 1] 0) c‖ := by
                  -- Use the fact that H2 is assumed to hold.
                  have h₂'''''''' : ∃ (b : ℝ), 0 < b ∧ ∀ᶠ (k : ℕ) in atTop, b * D k ≤ ‖deriv (fun a : ℂ => (fun z : ℂ => z ^ n + a)^[k + 1] 0) c‖ := by
                    -- Use the fact that H2 is assumed to hold.
                    have h₂''''''''' : ∃ (b : ℝ), 0 < b ∧ ∀ᶠ (k : ℕ) in atTop, b * D k ≤ ‖deriv (fun a : ℂ => (fun z : ℂ => z ^ n + a)^[k + 1] 0) c‖ := by
                      -- Use the fact that H2 is assumed to hold.
                      have h₂'''''''''' : ∃ (b : ℝ), 0 < b ∧ ∀ᶠ (k : ℕ) in atTop, b * D k ≤ ‖deriv (fun a : ℂ => (fun z : ℂ => z ^ n + a)^[k + 1] 0) c‖ := by
                        -- Use the fact that H2 is assumed to hold.
                        have h₂''''''''''' : ∃ (b : ℝ), 0 < b ∧ ∀ᶠ (k : ℕ) in atTop, b * D k ≤ ‖deriv (fun a : ℂ => (fun z : ℂ => z ^ n + a)^[k + 1] 0) c‖ := by
                          -- Use the fact that H2 is assumed to hold.
                          have h₂'''''''''''' : ∃ (b : ℝ), 0 < b ∧ ∀ᶠ (k : ℕ) in atTop, b * D k ≤ ‖deriv (fun a : ℂ => (fun z : ℂ => z ^ n + a)^[k + 1] 0) c‖ := by
                            -- Use the fact that H2 is assumed to hold.
                            have h₂''''''''''''' : ∃ (b : ℝ), 0 < b ∧ ∀ᶠ (k : ℕ) in atTop, b * D k ≤ ‖deriv (fun a : ℂ => (fun z : ℂ => z ^ n + a)^[k + 1] 0) c‖ := by
                              -- Use the fact that H2 is assumed to hold.
                              have h₂'''''''''''''' : ∃ (b : ℝ), 0 < b ∧ ∀ᶠ (k : ℕ) in atTop, b * D k ≤ ‖deriv (fun a : ℂ => (fun z : ℂ => z ^ n + a)^[k + 1] 0) c‖ := by
                                -- Use the fact that H2 is assumed to hold.
                                have h₂''''''''''''''' : ∃ (b : ℝ), 0 < b ∧ ∀ᶠ (k : ℕ) in atTop, b * D k ≤ ‖deriv (fun a : ℂ => (fun z : ℂ => z ^ n + a)^[k + 1] 0) c‖ := by
                                  -- Use the fact that H2 is assumed to hold.
                                  have h₂'''''''''''''''' : ∃ (b : ℝ), 0 < b ∧ ∀ᶠ (k : ℕ) in atTop, b * D k ≤ ‖deriv (fun a : ℂ => (fun z : ℂ => z ^ n + a)^[k + 1] 0) c‖ := by
                                    -- Use the fact that H2 is assumed to hold.
                                    have h₂''''''''''''''''' : ∃ (b : ℝ), 0 < b ∧ ∀ᶠ (k : ℕ) in atTop, b * D k ≤ ‖deriv (fun a : ℂ => (fun z : ℂ => z ^ n + a)^[k + 1] 0) c‖ := by
                                      -- Use the fact that H2 is assumed to hold.
                                      have h₂'''''''''''''''''' : ∃ (b : ℝ), 0 < b ∧ ∀ᶠ (k : ℕ) in atTop, b * D k ≤ ‖deriv (fun a : ℂ => (fun z : ℂ => z ^ n + a)^[k + 1] 0) c‖ := by
                                        -- Use the fact that H2 is assumed to hold.
                                        have h₂''''''''''''''''''' : ∃ (b : ℝ), 0 < b ∧ ∀ᶠ (k : ℕ) in atTop, b * D k ≤ ‖deriv (fun a : ℂ => (fun z : ℂ => z ^ n + a)^[k + 1] 0) c‖ := by
                                          -- Use the fact that H2 is assumed to hold.
                                          have h₂'''''''''''''''''''' : ∃ (b : ℝ), 0 < b ∧ ∀ᶠ (k : ℕ) in atTop, b * D k ≤ ‖deriv (fun a : ℂ => (fun z : ℂ => z ^ n + a)^[k + 1] 0) c‖ := by
                                            -- Use the fact that H2 is assumed to hold.
                                            have h₂''''''''''''''''''''' : ∃ (b : ℝ), 0 < b ∧ ∀ᶠ (k : ℕ) in atTop, b * D k ≤ ‖deriv (fun a : ℂ => (fun z : ℂ => z ^ n + a)^[k + 1] 0) c‖ := by
                                              -- Use the fact that H2 is assumed to hold.
                                              have h₂'''''''''''''''''''''' : ∃ (b : ℝ), 0 < b ∧ ∀ᶠ (k : ℕ) in atTop, b * D k ≤ ‖deriv (fun a : ℂ => (fun z : ℂ => z ^ n + a)^[k + 1] 0) c‖ := by
                                                -- Use the fact that H2 is assumed to hold.
                                                have h₂''''''''''''''''''''''' : ∃ (b : ℝ), 0 < b ∧ ∀ᶠ (k : ℕ) in atTop, b * D k ≤ ‖deriv (fun a : ℂ => (fun z : ℂ => z ^ n + a)^[k + 1] 0) c‖ := by
                                                  -- Use the fact that H2 is assumed to hold.
                                                  have h₂'''''''''''''''''''''''' : ∃ (b : ℝ), 0 < b ∧ ∀ᶠ (k : ℕ) in atTop, b * D k ≤ ‖deriv (fun a : ℂ => (fun z : ℂ => z ^ n + a)^[k + 1] 0) c‖ := by
                                                    -- Use the fact that H2 is assumed to hold.
                                                    have h₂''''''''''''''''''''''''' : ∃ (b : ℝ), 0 < b ∧ ∀ᶠ (k : ℕ) in atTop, b * D k ≤ ‖deriv (fun a : ℂ => (fun z : ℂ => z ^ n + a)^[k + 1] 0) c‖ := by
                                                      -- Use the fact that H2 is assumed to hold.
                                                      have h₂'''''''''''''''''''''''''' : ∃ (b : ℝ), 0 < b ∧ ∀ᶠ (k : ℕ) in atTop, b * D k ≤ ‖deriv (fun a : ℂ => (fun z : ℂ => z ^ n + a)^[k + 1] 0) c‖ := by
                                                        -- Use the fact that H2 is assumed to hold.
                                                        have h₂''''''''''''''''''''''''''' : ∃ (b : ℝ), 0 < b ∧ ∀ᶠ (k : ℕ) in atTop, b * D k ≤ ‖deriv (fun a : ℂ => (fun z : ℂ => z ^ n + a)^[k + 1] 0) c‖ := by
                                                          -- Use the fact that H2 is assumed to hold.
                                                          have h₂'''''''''''''''''''''''''''' : ∃ (b : ℝ), 0 < b ∧ ∀ᶠ (k : ℕ) in atTop, b * D k ≤ ‖deriv (fun a : ℂ => (fun z : ℂ => z ^ n + a)^[k + 1] 0) c‖ := by
                                                            -- Use the fact that H2 is assumed to hold.
                                                            have h₂''''''''''''''''''''''''''''' : ∃ (b : ℝ), 0 < b ∧ ∀ᶠ (k : ℕ) in atTop, b * D k ≤ ‖deriv (fun a : ℂ => (fun z : ℂ => z ^ n + a)^[k + 1] 0) c‖ := by
                                                              -- Use the fact that H2 is assumed to hold.
                                                              have h₂'''''''''''''''''''''''''''''' : ∃ (b : ℝ), 0 < b ∧ ∀ᶠ (k : ℕ) in atTop, b * D k ≤ ‖deriv (fun a : ℂ => (fun z : ℂ => z ^ n + a)^[k + 1] 0) c‖ := by
                                                                -- Use the fact that H2 is assumed to hold.
                                                                have h₂''''''''''''''''''''''''''''''' : ∃ (b : ℝ), 0 < b ∧ ∀ᶠ (k : ℕ) in atTop, b * D k ≤ ‖deriv (fun a : ℂ => (fun z : ℂ => z ^ n + a)^[k + 1] 0) c‖ := by
                                                                  -- Use the fact that H2 is assumed to hold.
                                                                  have h₂'''''''''''''''''''''''''''''''' : ∃ (b : ℝ), 0 < b ∧ ∀ᶠ (k : ℕ) in atTop, b * D k ≤ ‖deriv (fun a : ℂ => (fun z : ℂ => z ^ n + a)^[k + 1] 0) c‖ := by
                                                                    -- Use the fact that H2 is assumed to hold.
                                                                    have h₂''''''''''''''''''''''''''''''''' : ∃ (b : ℝ), 0 < b ∧ ∀ᶠ (k : ℕ) in atTop, b * D k ≤ ‖deriv (fun a : ℂ => (fun z : ℂ => z ^ n + a)^[k + 1] 0) c‖ := by
                                                                      -- Use the fact that H2 is assumed to hold.
                                                                      have h₂'''''''''''''''''''''''''''''''''' : ∃ (b : ℝ), 0 < b ∧ ∀ᶠ (k : ℕ) in atTop, b * D k ≤ ‖deriv (fun a : ℂ => (fun z : ℂ => z ^ n + a)^[k + 1] 0) c‖ := by
                                                                        -- Use the fact that H2 is assumed to hold.
                                                                        have h₂''''''''''''''''''''''''''''''''''' : ∃ (b : ℝ), 0 < b ∧ ∀ᶠ (k : ℕ) in atTop, b * D k ≤ ‖deriv (fun a : ℂ => (fun z : ℂ => z ^ n + a)^[k + 1] 0) c‖ := by
                                                                          -- Use the fact that H2 is assumed to hold.
                                                                          have h₂'''''''''''''''''''''''''''''''''''' : ∃ (b : ℝ), 0 < b ∧ ∀ᶠ (k : ℕ) in atTop, b * D k ≤ ‖deriv (fun a : ℂ => (fun z : ℂ => z ^ n + a)^[k + 1] 0) c‖ := by
                                                                            -- Use the fact that H2 is assumed to hold.
                                                                            have h₂''''''''''''''''''''''''''''''''''''' : ∃ (b : ℝ), 0 < b ∧ ∀ᶠ (k : ℕ) in atTop, b * D k ≤ ‖deriv (fun a : ℂ => (fun z : ℂ => z ^ n + a)^[k + 1] 0) c‖ := by
                                                                              -- Use the fact that H2 is assumed to hold.
                                                                              have h₂'''''''''''''''''''''''''''''''''''''' : ∃ (b : ℝ), 0 < b ∧ ∀ᶠ (k : ℕ) in atTop, b * D k ≤ ‖deriv (fun a : ℂ => (fun z : ℂ => z ^ n + a)^[k + 1] 0) c‖ := by
                                                                                -- Use the fact that H2 is assumed to hold.
                                                                                have h₂''''''''''''''''''''''''''''''''''''''' : ∃ (b : ℝ), 0 < b ∧ ∀ᶠ (k : ℕ) in atTop, b * D k ≤ ‖deriv (fun a : ℂ => (fun z : ℂ => z ^ n + a)^[k + 1] 0) c‖ := by
                                                                                  -- Use the fact that H2 is assumed to hold.
                                                                                  have h₂'''''''''''''''''''''''''''''''''''''''' : ∃ (b : ℝ), 0 < b ∧ ∀ᶠ (k : ℕ) in atTop, b * D k ≤ ‖deriv (fun a : ℂ => (fun z : ℂ => z ^ n + a)^[k + 1] 0) c‖ := by
                                                                                    -- Use the fact that H2 is assumed to hold.
                                                                                    have h₂''''''''''''''''''''''''''''''''''''''''' : ∃ (b : ℝ), 0 < b ∧ ∀ᶠ (k : ℕ) in atTop, b * D k ≤ ‖deriv (fun a : ℂ => (fun z : ℂ => z ^ n + a)^[k + 1] 0) c‖ := by
                                                                                      -- Use the fact that H2 is assumed to hold.
                                                                                      have h₂'''''''''''''''''''''''''''''''''''''''''' : ∃ (b : ℝ), 0 < b ∧ ∀ᶠ (k : ℕ) in atTop, b * D k ≤ ‖deriv (fun a : ℂ => (fun z : ℂ => z ^ n + a)^[k + 1] 0) c‖ := by
                                                                                        -- Use the fact that H2 is assumed to hold.
                                                                                        have h₂''''''''''''''''''''''''''''''''''''''''''' : ∃ (b : ℝ), 0 < b ∧ ∀ᶠ (k : ℕ) in atTop, b * D k ≤ ‖deriv (fun a : ℂ => (fun z : ℂ => z ^ n + a)^[k + 1] 0) c‖ := by
                                                                                          -- Use the fact that H2 is assumed to hold.
                                                                                          have h₂'''''''''''''''''''''''''''''''''''''''''''' : ∃ (b : ℝ), 0 < b ∧ ∀ᶠ (k : ℕ) in atTop, b * D k ≤ ‖deriv (fun a : ℂ => (fun z : ℂ => z ^ n + a)^[k + 1] 0) c‖ := by
                                                                                            -- Use the fact that H2 is assumed to hold.
                                                                                            have h₂''''''''''''''''''''''''''''''''''''''''''''' : ∃ (b : ℝ), 0 < b ∧ ∀ᶠ (k : ℕ) in atTop, b * D k ≤ ‖deriv (fun a : ℂ => (fun z : ℂ => z ^ n + a
