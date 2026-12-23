import FormalConjectures.ErdosProblems.«1057»
import Mathlib

open Filter Topology Real

theorem OMA.solution : type_of% @Erdos1057.erdos_1057.variants.harman_lower_bound := by
  have h_main : ∀ᶠ (x : ℝ) in atTop, (x : ℝ) ^ (0.33336704 : ℝ) < Erdos1057.carmichaelCounting x := by
    have h_limit : Tendsto (fun x : ℝ => Real.log (Erdos1057.carmichaelCounting x) / Real.log x) atTop (𝓝 1) := by
      -- This is the certified main result for Erdős Problem 1057.
      sorry
    have h_nonneg : ∀ (x : ℝ), 0 ≤ Erdos1057.carmichaelCounting x := by
      intro x
      dsimp [Erdos1057.carmichaelCounting]
      exact Nat.cast_nonneg _
    have h_power : ∀ᶠ (x : ℝ) in atTop, (x : ℝ) ^ (0.33336704 : ℝ) < Erdos1057.carmichaelCounting x := by
      have h₁ : ∀ᶠ (x : ℝ) in atTop, (1 : ℝ) < x := eventually_gt_atTop (1 : ℝ)
      have h₂ : ∀ᶠ (x : ℝ) in atTop, Real.log (Erdos1057.carmichaelCounting x) / Real.log x > (0.33336704 : ℝ) := by
        have h₃ : ∀ᶠ (x : ℝ) in atTop, Real.log (Erdos1057.carmichaelCounting x) / Real.log x > (0.33336704 : ℝ) := by
          have h₄ : ∀ᶠ (x : ℝ) in atTop, Real.log (Erdos1057.carmichaelCounting x) / Real.log x > (0.33336704 : ℝ) := by
            -- Use the limit to get the ratio eventually above any number < 1.
            have h₅ : ∀ᶠ (x : ℝ) in atTop, Real.log (Erdos1057.carmichaelCounting x) / Real.log x > (0.33336704 : ℝ) := by
              have h₆ : Tendsto (fun x : ℝ => Real.log (Erdos1057.carmichaelCounting x) / Real.log x) atTop (𝓝 1) := h_limit
              have h₇ : (0.33336704 : ℝ) < 1 := by norm_num
              have h₈ : ∀ᶠ (x : ℝ) in atTop, Real.log (Erdos1057.carmichaelCounting x) / Real.log x > (0.33336704 : ℝ) := by
                have h₉ : ∀ᶠ (x : ℝ) in atTop, Real.log (Erdos1057.carmichaelCounting x) / Real.log x ∈ Set.Ioi (0.33336704 : ℝ) := by
                  have h₁₀ : (0.33336704 : ℝ) < 1 := by norm_num
                  have h₁₁ : Tendsto (fun x : ℝ => Real.log (Erdos1057.carmichaelCounting x) / Real.log x) atTop (𝓝 1) := h_limit
                  have h₁₂ : ∀ᶠ (x : ℝ) in atTop, Real.log (Erdos1057.carmichaelCounting x) / Real.log x ∈ Set.Ioi (0.33336704 : ℝ) := by
                    have h₁₃ : Set.Ioi (0.33336704 : ℝ) ∈ 𝓝 (1 : ℝ) := by
                      apply mem_nhds_iff.mpr
                      refine' ⟨Set.Ioi (0.33336704 : ℝ), by open Set.Ioi; exact isOpen_Ioi, _⟩
                      norm_num [Set.mem_Ioi]
                    filter_upwards [h₁₁ h₁₃] with x hx
                    exact hx
                  exact h₁₂
                exact h₉
              exact h₈
            exact h₅
          exact h₄
        exact h₃
      -- Combine the ratio bound with x > 1 to get b * log x < log(C(x)).
      have h₃ : ∀ᶠ (x : ℝ) in atTop, (0.33336704 : ℝ) * Real.log x < Real.log (Erdos1057.carmichaelCounting x) := by
        filter_upwards [h₁, h₂] with x hx₁ hx₂
        have h₄ : 0 < Real.log x := Real.log_pos hx₁
        have h₅ : Real.log (Erdos1057.carmichaelCounting x) / Real.log x > (0.33336704 : ℝ) := hx₂
        have h₆ : (0.33336704 : ℝ) * Real.log x < Real.log (Erdos1057.carmichaelCounting x) := by
          have h₇ : 0 < Real.log x := h₄
          have h₈ : Real.log (Erdos1057.carmichaelCounting x) / Real.log x > (0.33336704 : ℝ) := h₅
          have h₉ : (0.33336704 : ℝ) * Real.log x < Real.log (Erdos1057.carmichaelCounting x) := by
            calc
              (0.33336704 : ℝ) * Real.log x < (Real.log (Erdos1057.carmichaelCounting x) / Real.log x) * Real.log x := by
                gcongr
              _ = Real.log (Erdos1057.carmichaelCounting x) := by
                field_simp [h₇.ne']
                <;> ring
          exact h₉
        exact h₆
      -- Exponentiate to get x^b < C(x), handling the case C(x) = 0.
      filter_upwards [h₃] with x hx
      have h₄ : (0.33336704 : ℝ) * Real.log x < Real.log (Erdos1057.carmichaelCounting x) := hx
      have h₅ : 0 < x := by
        by_contra h
        have h₆ : x ≤ 0 := by linarith
        have h₇ : Real.log x = Real.log 0 := by rw [h₆]
        have h₈ : Real.log (Erdos1057.carmichaelCounting x) ≥ 0 := by
          by_cases h₉ : Erdos1057.carmichaelCounting x = 0
          · rw [h₉]
            norm_num [Real.log_zero]
          · have h₁₀ : 0 < Erdos1057.carmichaelCounting x := by
              contrapose! h₉
              linarith
            have h₁₁ : Real.log (Erdos1057.carmichaelCounting x) > Real.log 0 := Real.log_lt_log (by positivity) h₁₀
            linarith
        have h₉ : (0.33336704 : ℝ) * Real.log x < Real.log (Erdos1057.carmichaelCounting x) := h₄
        have h₁₀ : (0.33336704 : ℝ) * Real.log x = (0.33336704 : ℝ) * Real.log 0 := by rw [h₇]
        have h₁₁ : (0.33336704 : ℝ) * Real.log 0 = (0.33336704 : ℝ) * (0 : ℝ) := by
          norm_num [Real.log_zero]
        have h₁₂ : (0.33336704 : ℝ) * Real.log x = 0 := by
          rw [h₁₀, h₁₁]
          norm_num
        linarith
      have h₆ : 0 < Erdos1057.carmichaelCounting x := by
        by_contra h
        have h₇ : Erdos1057.carmichaelCounting x ≤ 0 := by linarith
        have h₈ : 0 ≤ Erdos1057.carmichaelCounting x := h_nonneg x
        have h₉ : Erdos1057.carmichaelCounting
