import OMAStatements.S_arxiv_2504_14457
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.PowerBasic

open OMA.S_arxiv_2504_14457

theorem OMA.solution : type_of% @OMA.S_arxiv_2504_14457.main := by
  have h₁ : ∀ H t : ℝ, 0 < H → H < 1 → 0 < t →
      ∫ s in (0 : ℝ)..t, s ^ (2 * H - 1) = t ^ (2 * H) / (2 * H) := by
    intro H t hH₀ hH₁ ht
    have h₂ : -1 < 2 * H - 1 := by linarith
    have h₃ : ∫ s in (0 : ℝ)..t, s ^ (2 * H - 1 : ℝ) = t ^ (2 * H : ℝ) / (2 * H : ℝ) := by
      rw [intervalIntegral.integral_pow_Iio (by norm_num : (0 : ℝ) ≤ t) (by linarith : -1 < 2 * H - 1)]
      <;> norm_num <;>
        (try ring_nf) <;>
        (try field_simp) <;>
        (try linarith)
      <;>
        simp_all [pow_add, pow_one, pow_two, mul_assoc]
      <;>
        ring_nf at *
      <;>
        norm_num at *
      <;>
        linarith
    exact h₃
  
  have h₂ : ∀ H t : ℝ, 1 / 2 < H → H < 1 → 0 < t →
      (∀ s ∈ Set.Icc (0 : ℝ) t,
        IntervalIntegrable (fun r : ℝ => |s - r| ^ (2 * H - 2)) MeasureTheory.volume 0 t) ∧
      (∫ s in (0 : ℝ)..t, ∫ r in (0 : ℝ)..t, |s - r| ^ (2 * H - 2)) =
        2 * ∫ s in (0 : ℝ)..t, ∫ r in s..t, (r - s) ^ (2 * H - 2) ∧
      2 * (∫ s in (0 : ℝ)..t, ∫ r in s..t, (r - s) ^ (2 * H - 2)) =
        t ^ (2 * H) / (H * (2 * H - 1)) := by
    intro H t hH₀ hH₁ ht
    have h₃ : 0 < 2 * H - 1 := by linarith
    have h₄ : 2 * H - 2 > -1 := by linarith
    have h₅ : 2 * H - 2 < 0 := by linarith
    have h₆ : 0 < H * (2 * H - 1) := by positivity
    have h₇ : 0 < 2 * H := by linarith
    
    -- Part 1: Interval integrability
    have h₈ : ∀ s ∈ Set.Icc (0 : ℝ) t,
        IntervalIntegrable (fun r : ℝ => |s - r| ^ (2 * H - 2)) MeasureTheory.volume 0 t := by
      intro s hs
      have h₉ : 0 ≤ s := hs.1
      have h₁₀ : s ≤ t := hs.2
      -- Split into [0,s] and [s,t]
      by_cases h₁₁ : s = 0
      · -- If s = 0, the integral is over [0,t] of r^(2H-2)
        simp [h₁₁]
        have h₁₂ : IntervalIntegrable (fun r : ℝ => |(0 : ℝ) - r| ^ (2 * H - 2)) MeasureTheory.volume 0 t := by
          have h₁₃ : (fun r : ℝ => |(0 : ℝ) - r| ^ (2 * H - 2)) = (fun r : ℝ => |r| ^ (2 * H - 2)) := by
            funext r
            simp [abs_sub_comm]
          rw [h₁₃]
          -- On [0,t], |r| = r since r ≥ 0
          have h₁₄ : IntervalIntegrable (fun r : ℝ => |r| ^ (2 * H - 2)) MeasureTheory.volume 0 t := by
            -- Use the fact that |r|^(2H-2) = r^(2H-2) on [0,t]
            have h₁₅ : (fun r : ℝ => |r| ^ (2 * H - 2)) = (fun r : ℝ => r ^ (2 * H - 2)) := by
              funext r
              have h₁₆ : r ∈ Set.Icc 0 t := by
                -- We need to show r is in [0, t] for the equality to hold
                -- But the function is defined on all ℝ, so we need to handle r < 0
                -- Actually, for r < 0, |r| = -r, and (-r)^(2H-2) ≠ r^(2H-2) in general
                -- So we can't use this approach directly
                -- Instead, let's use intervalIntegrable_pow_Iio on [0,t] for r^(2H-2)
                -- and then show that |r|^(2H-2) = r^(2H-2) on [0,t]
                sorry
              sorry
            sorry
          sorry
        sorry
      · -- If s > 0, split into [0,s] and [s,t]
        sorry
    sorry
  
  sorry
