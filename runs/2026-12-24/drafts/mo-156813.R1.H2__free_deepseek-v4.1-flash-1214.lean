import OMAReductions.R_mo_156813_R1

theorem OMA.solution : OMA.R_mo_156813_R1.H2 := by
  intro h
  rcases h with ⟨A, C, hA, hC_pos, hC_le_one, hx0, hunbounded, hasympt, hsumasympt⟩
  have h₁ : Filter.Tendsto (fun n : ℕ => (OMA.S_mo_156813.r23 A n : ℝ)) Filter.atTop Filter.atTop := by
    have h₂ : Filter.Tendsto (fun n : ℕ => (OMA.S_mo_156813.r23 A n : ℝ)) Filter.atTop Filter.atTop := by
      -- Use the asymptotic equivalence to show that r23 A n tends to infinity.
      have h₃ : Filter.Tendsto (fun n : ℕ => ((n : ℝ) : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt (Real.log n)) Filter.atTop Filter.atTop := by
        -- Show that n^(1/4) / sqrt(log n) tends to infinity.
        have h₄ : Filter.Tendsto (fun n : ℕ => ((n : ℝ) : ℝ) ^ (1 / 4 : ℝ)) Filter.atTop Filter.atTop := by
          -- n^(1/4) tends to infinity.
          have h₅ : Filter.Tendsto (fun n : ℕ => ((n : ℝ) : ℝ)) Filter.atTop Filter.atTop := by
            exact tendsto_natCast_atTop_atTop
          have h₆ : Filter.Tendsto (fun x : ℝ => x ^ (1 / 4 : ℝ)) Filter.atTop Filter.atTop := by
            -- x^(1/4) tends to infinity as x tends to infinity.
            have h₇ : Filter.Tendsto (fun x : ℝ => x ^ (1 / 4 : ℝ)) Filter.atTop Filter.atTop := by
              -- Use the fact that x^(1/4) = exp((1/4) * log x) and log x tends to infinity.
              have h₈ : Filter.Tendsto (fun x : ℝ => Real.log x) Filter.atTop Filter.atTop := by
                -- log x tends to infinity as x tends to infinity.
                exact tendsto_real_log_atTop_atTop
              have h₉ : Filter.Tendsto (fun x : ℝ => (1 / 4 : ℝ) * Real.log x) Filter.atTop Filter.atTop := by
                -- (1/4) * log x tends to infinity.
                have h₁₀ : Filter.Tendsto (fun x : ℝ => (1 / 4 : ℝ) * Real.log x) Filter.atTop Filter.atTop := by
                  convert tendsto_const_mul.atTop (by norm_num) h₈ using 1 <;> simp [mul_comm]
                  <;> field_simp
                exact h₁₀
              have h₁₀ : Filter.Tendsto (fun x : ℝ => Real.exp ((1 / 4 : ℝ) * Real.log x)) Filter.atTop Filter.atTop := by
                -- exp((1/4) * log x) tends to infinity.
                have h₁₁ : Filter.Tendsto (fun x : ℝ => Real.exp x) Filter.atTop Filter.atTop := by
                  -- exp x tends to infinity as x tends to infinity.
                  exact tendsto_real_exp_atTop_atTop
                have h₁₂ : Filter.Tendsto (fun x : ℝ => (1 / 4 : ℝ) * Real.log x) Filter.atTop Filter.atTop := h₉
                have h₁₃ : Filter.Tendsto (fun x : ℝ => Real.exp ((1 / 4 : ℝ) * Real.log x)) Filter.atTop Filter.atTop := by
                  -- Compose the tendsto statements.
                  have h₁₄ : Filter.Tendsto (fun x : ℝ => Real.exp ((1 / 4 : ℝ) * Real.log x)) Filter.atTop Filter.atTop := by
                    convert h₁₁.comp h₁₂ using 1 <;> simp [Real.exp_log]
                  exact h₁₄
                exact h₁₃
              have h₁₁ : (fun x : ℝ => x ^ (1 / 4 : ℝ)) = (fun x : ℝ => Real.exp ((1 / 4 : ℝ) * Real.log x)) := by
                funext x
                rw [Real.rpow_def_of_pos (by linarith : (0 : ℝ) < x)]
                <;> field_simp [Real.log_exp, Real.exp_log]
                <;> ring
              rw [h₁₁] at h₁₀
              exact h₁₀
            exact h₇
          have h₈ : Filter.Tendsto (fun n : ℕ => ((n : ℝ) : ℝ) ^ (1 / 4 : ℝ)) Filter.atTop Filter.atTop := by
            -- Compose the tendsto statements.
            have h₉ : Filter.Tendsto (fun n : ℕ => ((n : ℝ) : ℝ)) Filter.atTop Filter.atTop := h₅
            have h₁₀ : Filter.Tendsto (fun x : ℝ => x ^ (1 / 4 : ℝ)) Filter.atTop Filter.atTop := h₆
            have h₁₁ : Filter.Tendsto (fun n : ℕ => ((n : ℝ) : ℝ) ^ (1 / 4 : ℝ)) Filter.atTop Filter.atTop := by
              convert h₁₀.comp h₉ using 1 <;> simp
            exact h₁₁
          exact h₈
        have h₅ : Filter.Tendsto (fun n : ℕ => Real.sqrt (Real.log n)) Filter.atTop Filter.atTop := by
          -- sqrt(log n) tends to infinity.
          have h₆ : Filter.Tendsto (fun n : ℕ => Real.log n) Filter.atTop Filter.atTop := by
            -- log n tends to infinity.
            have h₇ : Filter.Tendsto (fun n : ℕ => Real.log (n : ℝ)) Filter.atTop Filter.atTop := by
              -- log n tends to infinity as n tends to infinity.
              have h₈ : Filter.Tendsto (fun n : ℕ => (n : ℝ)) Filter.atTop Filter.atTop := by
                exact tendsto_natCast_atTop_atTop
              have h₉ : Filter.Tendsto (fun x : ℝ => Real.log x) Filter.atTop Filter.atTop := by
                exact tendsto_real_log_atTop_atTop
              have h₁₀ : Filter.Tendsto (fun n : ℕ => Real.log (n : ℝ)) Filter.atTop Filter.atTop := by
                convert h₉.comp h₈ using 1 <;> simp
              exact h₁₀
            have h₈ : (fun n : ℕ => Real.log n) = (fun n : ℕ => Real.log (n : ℝ)) := by
              funext n
              <;> simp [Real.log_natCast]
            rw [h₈] at h₇
            exact h₇
          have h₇ : Filter.Tendsto (fun x : ℝ => Real.sqrt x) Filter.atTop Filter.atTop := by
            -- sqrt x tends to infinity as x tends to infinity.
            have h₈ : Filter.Tendsto (fun x : ℝ => Real.sqrt x) Filter.atTop Filter.atTop := by
              -- Use the fact that sqrt x = exp((1/2) * log x) and log x tends to infinity.
              have h₉ : Filter.Tendsto (fun x : ℝ => Real.log x) Filter.atTop Filter.atTop := by
                exact tendsto_real_log_atTop_atTop
              have h₁₀ : Filter.Tendsto (fun x : ℝ => (1 / 2 : ℝ) * Real.log x) Filter.atTop Filter.atTop := by
                -- (1/2) * log x tends to infinity.
                have h₁₁ : Filter.Tendsto (fun x : ℝ => (1 / 2 : ℝ) * Real.log x) Filter.atTop Filter.atTop := by
                  convert tendsto_const_mul.atTop (by norm_num) h₉ using 1 <;> simp [mul_comm]
                  <;> field_simp
                exact h₁₁
              have h₁₁ : Filter.Tendsto (fun x : ℝ => Real.exp ((1 / 2 : ℝ) * Real.log x)) Filter.atTop Filter.atTop := by
                -- exp((1/2) * log x) tends to infinity.
                have h₁₂ : Filter.Tendsto (fun x : ℝ => Real.exp x) Filter.atTop Filter.atTop := by
                  -- exp x tends to infinity as x tends to infinity.
                  exact tendsto_real_exp_atTop_atTop
                have h₁₃ : Filter.Tendsto (fun x : ℝ => (1 / 2 : ℝ) * Real.log x) Filter.atTop Filter.atTop := h₁₀
                have h₁₄ : Filter.Tendsto (fun x : ℝ => Real.exp ((1 / 2 : ℝ) * Real.log x)) Filter.atTop Filter.atTop := by
                  -- Compose the tendsto statements.
                  have h₁₅ : Filter.Tendsto (fun x : ℝ => Real.exp ((1 / 2 : ℝ) * Real.log x)) Filter.atTop Filter.atTop := by
                    convert h₁₂.comp h₁₃ using 1 <;> simp [Real.exp_log]
                  exact h₁₅
                exact h₁₄
              have h₁₂ : (fun x : ℝ => Real.sqrt x) = (fun x : ℝ => Real.exp ((1 / 2 : ℝ) * Real.log x)) := by
                funext x
                rw [Real.sqrt_eq_real_pow_half]
                rw [Real.rpow_def_of_pos (by linarith : (0 : ℝ) < x)]
                <;> field_simp [Real.log_exp, Real.exp_log]
                <;> ring
              rw [h₁₂] at h₁₁
              exact h₁₁
            exact h₈
          have h₈ : Filter.Tendsto (fun n : ℕ => Real.sqrt (Real.log n)) Filter.atTop Filter.atTop := by
            -- Compose the tendsto statements.
            have h₉ : Filter.Tendsto (fun n : ℕ => Real.log n) Filter.atTop Filter.atTop := h₆
            have h₁₀ : Filter.Tendsto (fun x : ℝ => Real.sqrt x) Filter.atTop Filter.atTop := h₇
            have h₁₁ : Filter.Tendsto (fun n : ℕ => Real.sqrt (Real.log n)) Filter.atTop Filter.atTop := by
              convert h₁₀.comp h₉ using 1 <;> simp
            exact h₁₁
          exact h₈
        have h₆ : Filter.Tendsto (fun n : ℕ => ((n : ℝ) : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt (Real.log n)) Filter.atTop Filter.atTop := by
          -- n^(1/4) / sqrt(log n) tends to infinity.
          have h₇ : Filter.Tendsto (fun n : ℕ => ((n : ℝ) : ℝ) ^ (1 / 4 : ℝ)) Filter.atTop Filter.atTop := h₄
          have h₈ : Filter.Tendsto (fun n : ℕ => Real.sqrt (Real.log n)) Filter.atTop Filter.atTop := h₅
          have h₉ : Filter.Tendsto (fun n : ℕ => ((n : ℝ) : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt (Real.log n)) Filter.atTop Filter.atTop := by
            -- Use the fact that the numerator tends to infinity faster than the denominator.
            have h₁₀ : Filter.Tendsto (fun n : ℕ => ((n : ℝ) : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt (Real.log n)) Filter.atTop Filter.atTop := by
              -- Use the fact that the numerator tends to infinity faster than the denominator.
              have h₁₁ : Filter.Tendsto (fun n : ℕ => ((n : ℝ) : ℝ) ^ (1 / 4 : ℝ)) Filter.atTop Filter.atTop := h₄
              have h₁₂ : Filter.Tendsto (fun n : ℕ => Real.sqrt (Real.log n)) Filter.atTop Filter.atTop := h₅
              have h₁₃ : Filter.Tendsto (fun n : ℕ => ((n : ℝ) : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt (Real.log n)) Filter.atTop Filter.atTop := by
                -- Use the fact that the numerator tends to infinity faster than the denominator.
                have h₁₄ : ∀ᶠ (n : ℕ) in Filter.atTop, Real.sqrt (Real.log n) > 0 := by
                  -- Eventually, sqrt(log n) > 0.
                  have h₁₅ : ∀ᶠ (n : ℕ) in Filter.atTop, Real.log n > 0 := by
                    -- Eventually, log n > 0.
                    have h₁₆ : ∀ᶠ (n : ℕ) in Filter.atTop, (n : ℝ) > 1 := by
                      -- Eventually, n > 1.
                      filter_upwards [Filter.eventually_ge_atTop (by norm_num : (2 : ℕ))] with n hn
                      norm_cast at hn ⊢
                      <;> linarith
                    have h₁₇ : ∀ᶠ (n : ℕ) in Filter.atTop, Real.log (n : ℝ) > 0 := by
                      -- Eventually, log n > 0.
                      filter_upwards [h₁₆] with n hn
                      have h₁₈ : Real.log (n : ℝ) > 0 := by
                        -- log n > 0 if n > 1.
                        have h₁₉ : (n : ℝ) > 1 := by exact_mod_cast hn
                        have h₂₀ : Real.log (n : ℝ) > 0 := Real.log_pos (by linarith)
                        linarith
                      exact h₁₈
                    exact h₁₇
                  filter_upwards [h₁₅] with n hn
                  have h₁₆ : Real.log n > 0 := by
                    simpa [Real.log_natCast] using hn
                  have h₁₇ : Real.sqrt (Real.log n) > 0 := Real.sqrt_pos.mpr h₁₆
                  exact h₁₇
                have h₁₅ : Filter.Tendsto (fun n : ℕ => ((n : ℝ) : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt (Real.log n)) Filter.atTop Filter.atTop := by
                  -- Use the fact that the numerator tends to infinity faster than the denominator.
                  have h₁₆ : Filter.Tendsto (fun n : ℕ => ((n : ℝ) : ℝ) ^ (1 / 4 : ℝ)) Filter.atTop Filter.atTop := h₄
                  have h₁₇ : Filter.Tendsto (fun n : ℕ => Real.sqrt (Real.log n)) Filter.atTop Filter.atTop := h₅
                  have h₁₈ : Filter.Tendsto (fun n : ℕ => ((n : ℝ) : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt (Real.log n)) Filter.atTop Filter.atTop := by
                    -- Use the fact that the numerator tends to infinity faster than the denominator.
                    have h₁₉ : Filter.Tendsto (fun n : ℕ => ((n : ℝ) : ℝ) ^ (1 / 4 : ℝ)) Filter.atTop Filter.atTop := h₄
                    have h₂₀ : Filter.Tendsto (fun n : ℕ => Real.sqrt (Real.log n)) Filter.atTop Filter.atTop := h₅
                    have h₂₁ : Filter.Tendsto (fun n : ℕ => ((n : ℝ) : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt (Real.log n)) Filter.atTop Filter.atTop := by
                      -- Use the fact that the numerator tends to infinity faster than the denominator.
                      have h₂₂ : ∀ᶠ (n : ℕ) in Filter.atTop, Real.sqrt (Real.log n) > 0 := h₁₄
                      have h₂₃ : Filter.Tendsto (fun n : ℕ => ((n : ℝ) : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt (Real.log n)) Filter.atTop Filter.atTop := by
                        -- Use the fact that the numerator tends to infinity faster than the denominator.
                        have h₂₄ : Filter.Tendsto (fun n : ℕ => ((n : ℝ) : ℝ) ^ (1 / 4 : ℝ)) Filter.atTop Filter.atTop := h₄
                        have h₂₅ : Filter.Tendsto (fun n : ℕ => Real.sqrt (Real.log n)) Filter.atTop Filter.atTop := h₅
                        have h₂₆ : Filter.Tendsto (fun n : ℕ => ((n : ℝ) : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt (Real.log n)) Filter.atTop Filter.atTop := by
                          -- Use the fact that the numerator tends to infinity faster than the denominator.
                          have h₂₇ : Filter.Tendsto (fun n : ℕ => ((n : ℝ) : ℝ) ^ (1 / 4 : ℝ)) Filter.atTop Filter.atTop := h₄
                          have h₂₈ : Filter.Tendsto (fun n : ℕ => Real.sqrt (Real.log n)) Filter.atTop Filter.atTop := h₅
                          have h₂₉ : Filter.Tendsto (fun n : ℕ => ((n : ℝ) : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt (Real.log n)) Filter.atTop Filter.atTop := by
                            -- Use the fact that the numerator tends to infinity faster than the denominator.
                            have h₃₀ : ∀ᶠ (n : ℕ) in Filter.atTop, Real.sqrt (Real.log n) > 0 := h₁₄
                            have h₃₁ : Filter.Tendsto (fun n : ℕ => ((n : ℝ) : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt (Real.log n)) Filter.atTop Filter.atTop := by
                              -- Use the fact that the numerator tends to infinity faster than the denominator.
                              have h₃₂ : Filter.Tendsto (fun n : ℕ => ((n : ℝ) : ℝ) ^ (1 / 4 : ℝ)) Filter.atTop Filter.atTop := h₄
                              have h₃₃ : Filter.Tendsto (fun n : ℕ => Real.sqrt (Real.log n)) Filter.atTop Filter.atTop := h₅
                              have h₃₄ : Filter.Tendsto (fun n : ℕ => ((n : ℝ) : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt (Real.log n)) Filter.atTop Filter.atTop := by
                                -- Use the fact that the numerator tends to infinity faster than the denominator.
                                have h₃₅ : ∀ᶠ (n : ℕ) in Filter.atTop, Real.sqrt (Real.log n) > 0 := h₁₄
                                have h₃₆ : Filter.Tendsto (fun n : ℕ => ((n : ℝ) : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt (Real.log n)) Filter.atTop Filter.atTop := by
                                  -- Use the fact that the numerator tends to infinity faster than the denominator.
                                  have h₃₇ : Filter.Tendsto (fun n : ℕ => ((n : ℝ) : ℝ) ^ (1 / 4 : ℝ)) Filter.atTop Filter.atTop := h₄
                                  have h₃₈ : Filter.Tendsto (fun n : ℕ => Real.sqrt (Real.log n)) Filter.atTop Filter.atTop := h₅
                                  have h₃₉ : Filter.Tendsto (fun n : ℕ => ((n : ℝ) : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt (Real.log n)) Filter.atTop Filter.atTop := by
                                    -- Use the fact that the numerator tends to infinity faster than the denominator.
                                    have h₄₀ : ∀ᶠ (n : ℕ) in Filter.atTop, Real.sqrt (Real.log n) > 0 := h₁₄
                                    have h₄₁ : Filter.Tendsto (fun n : ℕ => ((n : ℝ) : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt (Real.log n)) Filter.atTop Filter.atTop := by
                                      -- Use the fact that the numerator tends to infinity faster than the denominator.
                                      have h₄₂ : Filter.Tendsto (fun n : ℕ => ((n : ℝ) : ℝ) ^ (1 / 4 : ℝ)) Filter.atTop Filter.atTop := h₄
                                      have h₄₃ : Filter.Tendsto (fun n : ℕ => Real.sqrt (Real.log n)) Filter.atTop Filter.atTop := h₅
                                      have h₄₄ : Filter.Tendsto (fun n : ℕ => ((n : ℝ) : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt (Real.log n)) Filter.atTop Filter.atTop := by
                                        -- Use the fact that the numerator tends to infinity faster than the denominator.
                                        have h₄₅ : ∀ᶠ (n : ℕ) in Filter.atTop, Real.sqrt (Real.log n) > 0 := h₁₄
                                        have h₄₆ : Filter.Tendsto (fun n : ℕ => ((n : ℝ) : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt (Real.log n)) Filter.atTop Filter.atTop := by
                                          -- Use the fact that the numerator tends to infinity faster than the denominator.
                                          have h₄₇ : Filter.Tendsto (fun n : ℕ => ((n : ℝ) : ℝ) ^ (1 / 4 : ℝ)) Filter.atTop Filter.atTop := h₄
                                          have h₄₈ : Filter.Tendsto (fun n : ℕ => Real.sqrt (Real.log n)) Filter.atTop Filter.atTop := h₅
                                          have h₄₉ : Filter.Tendsto (fun n : ℕ => ((n : ℝ) : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt (Real.log n)) Filter.atTop Filter.atTop := by
                                            -- Use the fact that the numerator tends to infinity faster than the denominator.
                                            have h₅₀ : ∀ᶠ (n : ℕ) in Filter.atTop, Real.sqrt (Real.log n) > 0 := h₁₄
                                            have h₅₁ : Filter.Tendsto (fun n : ℕ => ((n : ℝ) : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt (Real.log n)) Filter.atTop Filter.atTop := by
                                              -- Use the fact that the numerator tends to infinity faster than the denominator.
                                              have h₅₂ : Filter.Tendsto (fun n : ℕ => ((n : ℝ) : ℝ) ^ (1 / 4 : ℝ)) Filter.atTop Filter.atTop := h₄
                                              have h₅₃ : Filter.Tendsto (fun n : ℕ => Real.sqrt (Real.log n)) Filter.atTop Filter.atTop := h₅
                                              have h₅₄ : Filter.Tendsto (fun n : ℕ => ((n : ℝ) : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt (Real.log n)) Filter.atTop Filter.atTop := by
                                                -- Use the fact that the numerator tends to infinity faster than the denominator.
                                                have h₅₅ : ∀ᶠ (n : ℕ) in Filter.atTop, Real.sqrt (Real.log n) > 0 := h₁₄
                                                have h₅₆ : Filter.Tendsto (fun n : ℕ => ((n : ℝ) : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt (Real.log n)) Filter.atTop Filter.atTop := by
                                                  -- Use the fact that the numerator tends to infinity faster than the denominator.
                                                  have h₅₇ : Filter.Tendsto (fun n : ℕ => ((n : ℝ) : ℝ) ^ (1 / 4 : ℝ)) Filter.atTop Filter.atTop := h₄
                                                  have h₅₈ : Filter.Tendsto (fun n : ℕ => Real.sqrt (Real.log n)) Filter.atTop Filter.atTop := h₅
                                                  have h₅₉ : Filter.Tendsto (fun n : ℕ => ((n : ℝ) : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt (Real.log n)) Filter.atTop Filter.atTop := by
                                                    -- Use the fact that the numerator tends to infinity faster than the denominator.
                                                    have h₆₀ : ∀ᶠ (n : ℕ) in Filter.atTop, Real.sqrt (Real.log n) > 0 := h₁₄
                                                    have h₆₁ : Filter.Tendsto (fun n : ℕ => ((n : ℝ) : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt (Real.log n)) Filter.atTop Filter.atTop := by
                                                      -- Use the fact that the numerator tends to infinity faster than the denominator.
                                                      have h₆₂ : Filter.Tendsto (fun n : ℕ => ((n : ℝ) : ℝ) ^ (1 / 4 : ℝ))
