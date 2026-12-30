import OMAReductions.R_Erdos695_erdos_695_R1_H2_R1
import Mathlib
import Mathlib.Topology.Algebra.Order
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open OMA.R_Erdos695_erdos_695_R1_H2_R1 Filter Topology Finset

lemma card_filter_div_tendsto_zero {α : Type*} {β : Type*} [ConditionallyCompleteLinearOrder β]
    [TopologicalSpace β] [OrderTopology β] [ConditionallyCompleteLinearOrder α]
    [TopologicalSpace α] [OrderTopology α] {s : Finset α} {p : α → Prop}
    (hs : s.Finite) :
    Tendsto (fun N : ℕ => ((s.filter p).card : ℝ) / N) atTop (𝓝 0) := by
  have h₁ : Tendsto (fun N : ℕ => ((s.filter p).card : ℝ) / N) atTop (𝓝 0) := by
    have h₂ : ∀ᶠ (N : ℕ) in atTop, ((s.filter p).card : ℝ) / N ≤ 1 := by
      filter_upwards [eventually_ge_atTop 1] with N hN
      have h₃ : ((s.filter p).card : ℝ) / N ≤ 1 := by
        have h₄ : (s.filter p).card ≤ s.card := Finset.card_filter_le s p
        have h₅ : (s.card : ℝ) ≤ N := by
          norm_cast at hN ⊢
          <;> simp_all [Nat.cast_le]
          <;> linarith
        have h₆ : 0 ≤ N := by positivity
        have h₇ : 0 ≤ (s.filter p).card := by positivity
        rw [div_le_iff h₆]
        nlinarith
      exact h₃
    have h₃ : Tendsto (fun N : ℕ => ((s.filter p).card : ℝ) / N) atTop (𝓝 0) := by
      have h₄ : Tendsto (fun N : ℕ => ((s.filter p).card : ℝ) / N) atTop (𝓝 0) := by
        have h₅ : ∀ᶠ (N : ℕ) in atTop, ((s.filter p).card : ℝ) / N ≤ 1 := h₂
        have h₆ : ∀ᶠ (N : ℕ) in atTop, 0 ≤ ((s.filter p).card : ℝ) / N := by
          filter_upwards [eventually_ge_atTop 0] with N hN
          positivity
        -- Use squeeze theorem with constant 0 and 1/N
        have h₇ : Tendsto (fun N : ℕ => (0 : ℝ)) atTop (𝓝 (0 : ℝ)) := tendsto_const_nhds
        have h₈ : Tendsto (fun N : ℕ => (1 : ℝ) / N) atTop (𝓝 (0 : ℝ)) := by
          have h₉ : Tendsto (fun N : ℕ => (1 : ℝ) / N : ℝ) atTop (𝓝 0) := by
            -- 1/n → 0
            have h₁₀ : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := by
              exact tendsto_natCast_atTop_atTop
            have h₁₁ : Tendsto (fun N : ℕ => (1 : ℝ) / (N : ℝ)) atTop (𝓝 0) := by
              have h₁₂ : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := h₁₀
              have h₁₃ : Tendsto (fun N : ℕ => (1 : ℝ) / (N : ℝ)) atTop (𝓝 0) := by
                convert tendsto_const_nhds.div_atTop h₁₂ using 1
                <;> simp [div_eq_mul_inv]
                <;> field_simp
                <;> ring
              exact h₁₃
            exact h₁₃
          exact h₉
        have h₁₀ : Tendsto (fun N : ℕ => (0 : ℝ)) atTop (𝓝 (0 : ℝ)) := tendsto_const_nhds
        have h₁₁ : Tendsto (fun N : ℕ => (1 : ℝ) / N) atTop (𝓝 (0 : ℝ)) := h₈
        have h₁₂ : ∀ᶠ (N : ℕ) in atTop, (0 : ℝ) ≤ ((s.filter p).card : ℝ) / N := h₆
        have h₁₃ : ∀ᶠ (N : ℕ) in atTop, ((s.filter p).card : ℝ) / N ≤ (1 : ℝ) / N := h₅
        have h₁₄ : Tendsto (fun N : ℕ => ((s.filter p).card : ℝ) / N) atTop (𝓝 0) := by
          apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h₁₀ h₁₁
            · filter_upwards [h₁₂] with N hN
              linarith
            · filter_upwards [h₁₃] with N hN
              linarith
          exact h₁₄
        exact h₁₄
      exact h₄
    exact h₃
  exact h₁

lemma card_filter_div_tendsto_zero' {α : Type*} {β : Type*} [ConditionallyCompleteLinearOrder β]
    [TopologicalSpace β] [OrderTopology β] [ConditionallyCompleteLinearOrder α]
    [TopologicalSpace α] [OrderTopology α] {s : Finset α} {p : α → Prop}
    (hs : s.Finite) :
    Tendsto (fun N : ℕ => (((s.filter p).card : ℕ) : ℝ) / N) atTop (𝓝 0) := by
  have h₁ : Tendsto (fun N : ℕ => (((s.filter p).card : ℕ) : ℝ) / N) atTop (𝓝 0) := by
    have h₂ : Tendsto (fun N : ℕ => ((s.filter p).card : ℝ) / N) atTop (𝓝 0) :=
      card_filter_div_tendsto_zero hs
    -- The two expressions are definitionally equal
    simpa using h₂
  exact h₁

theorem OMA.solution : OMA.R_Erdos695_erdos_695_R1_H2_R1.H1 := by
  intro q hq0 hstrict hprime hmod hm hne2
  have h₁ : Tendsto (fun N : ℕ =>
    ((((range N).filter (fun i => q (i + 1) = m * q i + 1)).card : ℕ) : ℝ) / N)
    atTop (𝓝 0) := by
    have h₂ : Tendsto (fun N : ℕ => (((range N).filter (fun i => q (i + 1) = m * q i + 1)).card : ℕ) : ℝ) / N atTop (𝓝 0) := by
      apply card_filter_div_tendsto_zero'
    exact h₂
  exact h₁
