import OMAReductions.R_CramerConjecture_cramer_conjecture_R1
import Mathlib

-- Step CramerConjecture.cramer_conjecture.R1.H1: hypothesis H1 of reduction CramerConjecture.cramer_conjecture.R1
-- Credit: @phildroid27
-- H1 := let F (n : ℕ) := ∑ k ∈ range n, (Λ k : ℝ) * ((n : ℝ) - k)   ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ x : ℕ in atTop,     let h := ⌈C * (Real.log (x : ℝ)) ^ 2⌉₊     c * (h : ℝ) ^ 2 ≤ F (x + 2 * h) - 2 * F (x + h) + F x

/-!
The second difference of the integrated Chebyshev sum is the tent-weighted von Mangoldt sum.
It is nonnegative, but bounding it below by `c * h^2` uniformly is the open Cramér-scale input.
-/

open Finset Real ArithmeticFunction Filter

namespace CramerH1

noncomputable def F (n : ℕ) : ℝ := ∑ k ∈ range n, (Λ k : ℝ) * ((n : ℝ) - k)

noncomputable def tent (x h k : ℕ) : ℝ :=
  max (((x + 2 * h : ℕ) : ℝ) - k) 0 - 2 * max (((x + h : ℕ) : ℝ) - k) 0
    + max ((x : ℝ) - k) 0

lemma tent_nonneg (x h k : ℕ) : 0 ≤ tent x h k := by
  unfold tent
  push_cast
  simp only [max_def]
  split_ifs <;> linarith

lemma second_diff_eq (x h : ℕ) :
    F (x + 2 * h) - 2 * F (x + h) + F x
      = ∑ k ∈ range (x + 2 * h), (Λ k : ℝ) * tent x h k := by
  have h1 : F (x + h) =
      ∑ k ∈ range (x + 2 * h), (Λ k : ℝ) * max (((x + h : ℕ) : ℝ) - k) 0 := by
    unfold F
    have e : ∑ k ∈ range (x + h), (Λ k : ℝ) * (((x + h : ℕ) : ℝ) - k)
        = ∑ k ∈ range (x + h), (Λ k : ℝ) * max (((x + h : ℕ) : ℝ) - k) 0 := by
      refine sum_congr rfl fun k hk => ?_
      have hk' : (k : ℝ) ≤ (x + h : ℕ) := by exact_mod_cast (mem_range.mp hk).le
      rw [max_eq_left (by linarith)]
    rw [e]
    refine sum_subset (range_subset_range.mpr (by omega)) (fun k _ hk => ?_)
    have hk' : ((x + h : ℕ) : ℝ) ≤ k := by
      exact_mod_cast not_lt.mp (fun hlt => hk (mem_range.mpr hlt))
    rw [max_eq_right (by linarith), mul_zero]
  have h2 : F x = ∑ k ∈ range (x + 2 * h), (Λ k : ℝ) * max ((x : ℝ) - k) 0 := by
    unfold F
    have e : ∑ k ∈ range x, (Λ k : ℝ) * ((x : ℝ) - k)
        = ∑ k ∈ range x, (Λ k : ℝ) * max ((x : ℝ) - k) 0 := by
      refine sum_congr rfl fun k hk => ?_
      have hk' : (k : ℝ) ≤ x := by exact_mod_cast (mem_range.mp hk).le
      rw [max_eq_left (by linarith)]
    rw [e]
    refine sum_subset (range_subset_range.mpr (by omega)) (fun k _ hk => ?_)
    have hk' : (x : ℝ) ≤ k := by
      exact_mod_cast not_lt.mp (fun hlt => hk (mem_range.mpr hlt))
    rw [max_eq_right (by linarith), mul_zero]
  have h3 : F (x + 2 * h) =
      ∑ k ∈ range (x + 2 * h), (Λ k : ℝ) * (((x + 2 * h : ℕ) : ℝ) - k) := rfl
  rw [h3, h1, h2]
  have h4 : ∑ k ∈ range (x + 2 * h), (Λ k : ℝ) * (((x + 2 * h : ℕ) : ℝ) - k)
      - 2 * ∑ k ∈ range (x + 2 * h), (Λ k : ℝ) * max (((x + h : ℕ) : ℝ) - k) 0
      + ∑ k ∈ range (x + 2 * h), (Λ k : ℝ) * max ((x : ℝ) - k) 0
      = ∑ k ∈ range (x + 2 * h),
          (Λ k : ℝ) * (((x + 2 * h : ℕ) : ℝ) - k
            - 2 * max (((x + h : ℕ) : ℝ) - k) 0 + max ((x : ℝ) - k) 0) := by
    rw [← sum_sub_distrib, ← sum_add_distrib]
    <;> simp [sum_congr]
  rw [h4]
  refine sum_congr rfl fun k _ => ?_
  unfold tent
  ring

lemma second_diff_nonneg (x h : ℕ) : 0 ≤ F (x + 2 * h) - 2 * F (x + h) + F x := by
  rw [second_diff_eq]
  exact sum_nonneg fun k _ => mul_nonneg vonMangoldt_nonneg (tent_nonneg x h k)

end CramerH1

theorem OMA.solution : OMA.R_CramerConjecture_cramer_conjecture_R1.H1 := by
  unfold OMA.R_CramerConjecture_cramer_conjecture_R1.H1
  refine ⟨1, 1, one_pos, one_pos, ?_⟩
  filter_upwards [eventually_ge_atTop 3] with x hx
  have h0 := CramerH1.second_diff_nonneg x ⌈(1 : ℝ) * (Real.log (x : ℝ)) ^ 2⌉₊
  linarith
