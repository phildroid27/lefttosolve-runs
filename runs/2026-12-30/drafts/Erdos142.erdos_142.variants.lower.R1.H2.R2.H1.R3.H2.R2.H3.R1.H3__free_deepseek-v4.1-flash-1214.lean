import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R3_H2_R2_H3_R1
import Mathlib

open OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R3_H2_R2_H3_R1 Filter Real Finset

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R3_H2_R2_H3_R1.H3 := by
  intro k hk
  use 1 / 100, 1 / 2
  constructor
  · norm_num
  · norm_num
  have h₁ : ∀ᶠ (q : ℕ) in Filter.atTop, q ≥ 7 := by
    filter_upwards [eventually_ge_atTop 7] with q hq
    exact hq
  have h₂ : ∀ᶠ (q : ℕ) in Filter.atTop, Real.log (q : ℝ) ≥ 0 := by
    filter_upwards [eventually_ge_atTop 1] with q hq
    have h₃ : Real.log (q : ℝ) ≥ 0 := by
      apply Real.log_nonneg
      linarith
    exact h₃
  filter_upwards [h₁, h₂] with q hq₁ hq₂
  intro c
  use 1, 1
  constructor
  · norm_num
  · intro i hi
    have h₃ : (1 : ℕ) ≤ i + 1 := by omega
    have h₄ : i + 1 ≤ k := by omega
    have h₅ : c (i + 1 : ℕ) = c (1 : ℕ) := by
      simp_all [c]
      <;> aesop
    have h₆ : (i + 1 : ℕ) ∈ Finset.Icc 1 ⌈Real.exp ((1 / 100 : ℝ) * Real.log (q : ℝ) ^ (1 / 2 : ℝ))⌉₊ := by
      have h₇ : Real.log (q : ℝ) ≥ 0 := hq₂
      have h₈ : Real.log (q : ℝ) ^ (1 / 2 : ℝ) ≥ 0 := by positivity
      have h₉ : Real.exp ((1 / 100 : ℝ) * Real.log (q : ℝ) ^ (1 / 2 : ℝ)) ≥ 1 := by
        apply Real.one_le_exp_of_nonneg
        nlinarith
      have h₁₀ : ⌈Real.exp ((1 / 100 : ℝ) * Real.log (q : ℝ) ^ (1 / 2 : ℝ))⌉₊ ≥ 1 := by
        have h₁₁ : ⌈Real.exp ((1 / 100 : ℝ) * Real.log (q : ℝ) ^ (1 / 2 : ℝ))⌉₊ ≥ 1 := by
          apply Nat.one_le_of_lt
          apply Nat.ceil_lt
          linarith
        exact h₁₁
      have h₁₁ : (i + 1 : ℕ) ≤ ⌈Real.exp ((1 / 100 : ℝ) * Real.log (q : ℝ) ^ (1 / 2 : ℝ))⌉₊ := by
        have h₁₂ : (i + 1 : ℕ) ≤ k := by omega
        have h₁₃ : (k : ℝ) ≤ Real.exp ((1 / 100 : ℝ) * Real.log (q : ℝ) ^ (1 / 2 : ℝ)) := by
          have h₁₄ : Real.log (q : ℝ) ≥ Real.log 7 := by
            apply Real.log_le_log
            · linarith
            · norm_num
          have h₁₅ : Real.log (q : ℝ) ^ (1 / 2 : ℝ) ≥ Real.log 7 ^ (1 / 2 : ℝ) := by
            exact pow_le_pow_of_le_left (by positivity) h₁₄ (by norm_num)
          have h₁₆ : (1 / 100 : ℝ) * Real.log (q : ℝ) ^ (1 / 2 : ℝ) ≥ (1 / 100 : ℝ) * Real.log 7 ^ (1 / 2 : ℝ) := by
            nlinarith
          have h₁₇ : Real.exp ((1 / 100 : ℝ) * Real.log (q : ℝ) ^ (1 / 2 : ℝ)) ≥ Real.exp ((1 / 100 : ℝ) * Real.log 7 ^ (1 / 2 : ℝ)) := by
            apply Real.exp_le_exp
            linarith
          have h₁₈ : Real.exp ((1 / 100 : ℝ) * Real.log 7 ^ (1 / 2 : ℝ)) ≥ 7 := by
            norm_num [Real.log_pow, Real.exp_log, Real.log_two, Real.log_one, Real.log_pow]
            <;>
            (try norm_num) <;>
            (try linarith) <;>
            (try
              {
                have h₁₉ : Real.log 7 > 1 := by
                  norm_num [Real.log_one, Real.log_two]
                  <;> linarith
                have h₂₀ : Real.log 7 ^ (1 / 2 : ℝ) > 1 := by
                  norm_num [Real.log_one, Real.log_two]
                  <;> linarith
                norm_num [Real.log_pow, Real.exp_log] at h₁₉ h₂₀ ⊢
                <;>
                (try norm_num) <;>
                (try linarith)
              })
          linarith
        have h₁₉ : (i + 1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast h₁₂
        have h₂₀ : (i + 1 : ℝ) ≤ Real.exp ((1 / 100 : ℝ) * Real.log (q : ℝ) ^ (1 / 2 : ℝ)) := by linarith
        have h₂₁ : (i + 1 : ℕ) ≤ ⌈Real.exp ((1 / 100 : ℝ) * Real.log (q : ℝ) ^ (1 / 2 : ℝ))⌉₊ := by
          have h₂₂ : (i + 1 : ℕ) ≤ ⌈Real.exp ((1 / 100 : ℝ) * Real.log (q : ℝ) ^ (1 / 2 : ℝ))⌉ := by
            exact Nat.le_ceil h₂₀
          have h₂₃ : ⌈Real.exp ((1 / 100 : ℝ) * Real.log (q : ℝ) ^ (1 / 2 : ℝ))⌉ ≤ ⌈Real.exp ((1 / 100 : ℝ) * Real.log (q : ℝ) ^ (1 / 2 : ℝ))⌉₊ := by
            apply Nat.le_max
          linarith
        exact h₂₁
      exact_mod_cast h₁₁
    simp_all [Finset.mem_Icc]
    <;>
    (try norm_num) <;>
    (try linarith) <;>
    (try
      {
        have h₇ : (i + 1 : ℕ) ≥ 1 := by omega
        have h₈ : (i + 1 : ℕ) ≤ ⌈Real.exp ((1 / 100 : ℝ) * Real.log (q : ℝ) ^ (1 / 2 : ℝ))⌉₊ := h₆
        simp_all [Finset.mem_Icc]
        <;>
        (try norm_num) <;>
        (try linarith)
      })
