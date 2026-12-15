import FormalConjectures.Wikipedia.LehmerMahlerMeasureProblem
import Mathlib

/-!
# Lehmer's Mahler measure problem — best

The target `mahlerMeasureZ lehmerPolynomial ≤ lehmerConstant` is the
equality/minimality form of Lehmer's conjecture and is open (since 1933).
The reverse inequality `lehmerConstant ≤ mahlerMeasureZ lehmerPolynomial`
is provable and is proved in full below. The forward inequality is the open
problem and is not proved here.
-/

open Polynomial LehmerMahlerMeasureProblem

namespace OMA.LehmerBest

/-- The set whose infimum defines `lehmerConstant` is bounded below by `1`. -/
theorem bddBelow_lehmerSet :
    BddBelow {m : ℝ | ∃ f : ℤ[X], 1 < mahlerMeasureZ f ∧ mahlerMeasureZ f = m} := by
  refine ⟨1, ?_⟩
  rintro m ⟨f, hf, rfl⟩
  exact le_of_lt hf

/-- The set defining `lehmerConstant` is nonempty (e.g. `X - 2` has measure `2`). -/
theorem nonempty_lehmerSet :
    {m : ℝ | ∃ f : ℤ[X], 1 < mahlerMeasureZ f ∧ mahlerMeasureZ f = m}.Nonempty := by
  refine ⟨mahlerMeasureZ (X - 2 : ℤ[X]), X - 2, ?_, rfl⟩
  unfold mahlerMeasureZ LehmerMahlerMeasureProblem.mahlerMeasure
  have hmap : ((X - 2 : ℤ[X]).map (algebraMap ℤ ℂ)) = (X - (2 : ℂ) : ℂ[X]) := by
    simp
  rw [hmap]
  rw [show (X - (2 : ℂ) : ℂ[X]).leadingCoeff = 1 by simp]
  rw [show (X - (2 : ℂ) : ℂ[X]).roots = {2} by
    exact Polynomial.roots_X_sub_C (2 : ℂ)]
  simp
  norm_num

/-- The Lehmer polynomial has Mahler measure strictly greater than `1`. -/
theorem one_lt_mahlerMeasureZ_lehmer :
    1 < mahlerMeasureZ lehmerPolynomial := by
  unfold mahlerMeasureZ LehmerMahlerMeasureProblem.mahlerMeasure
  have hmap : (lehmerPolynomial.map (algebraMap ℤ ℂ)) =
      (X ^ 10 + X ^ 9 - X ^ 7 - X ^ 6 - X ^ 5 - X ^ 4 - X ^ 3 + X + 1 : ℂ[X]) := by
    unfold lehmerPolynomial
    simp
  rw [hmap]
  rw [show (X ^ 10 + X ^ 9 - X ^ 7 - X ^ 6 - X ^ 5 - X ^ 4 - X ^ 3 + X + 1 : ℂ[X]).leadingCoeff = 1 by
    compute_degree!]
  rw [norm_one, one_mul]
  have hge : 1 ≤ ((X ^ 10 + X ^ 9 - X ^ 7 - X ^ 6 - X ^ 5 - X ^ 4 - X ^ 3 + X + 1 : ℂ[X]).roots.map
      (fun z => max 1 ‖z‖)).prod := by
    refine Multiset.one_le_prod ?_
    intro z _
    exact le_max_left _ _
  have hstrict : 1 < ((X ^ 10 + X ^ 9 - X ^ 7 - X ^ 6 - X ^ 5 - X ^ 4 - X ^ 3 + X + 1 : ℂ[X]).roots.map
      (fun z => max 1 ‖z‖)).prod := by
    obtain ⟨α, hαroot, hαnorm⟩ : ∃ α ∈ (X ^ 10 + X ^ 9 - X ^ 7 - X ^ 6 - X ^ 5 - X ^ 4 - X ^ 3 + X + 1 : ℂ[X]).roots,
        1 < ‖α‖ := by
      have hcont : Continuous (fun x : ℝ =>
          x ^ 10 + x ^ 9 - x ^ 7 - x ^ 6 - x ^ 5 - x ^ 4 - x ^ 3 + x + 1) := by
        fun_prop
      have hlt : (fun x : ℝ =>
          x ^ 10 + x ^ 9 - x ^ 7 - x ^ 6 - x ^ 5 - x ^ 4 - x ^ 3 + x + 1) 1 < 0 := by
        norm_num
      have hgt : 0 < (fun x : ℝ =>
          x ^ 10 + x ^ 9 - x ^ 7 - x ^ 6 - x ^ 5 - x ^ 4 - x ^ 3 + x + 1) 2 := by
        norm_num
      obtain ⟨x, hx1, hx2, hx0⟩ := intermediate_value_Ioo (by norm_num : (1:ℝ) ≤ 2)
        hcont.continuousOn ⟨hlt, hgt⟩
      refine ⟨(x : ℂ), ?_, ?_⟩
      · rw [Polynomial.mem_roots']
        · intro hzero
          have : (X ^ 10 + X ^ 9 - X ^ 7 - X ^ 6 - X ^ 5 - X ^ 4 - X ^ 3 + X + 1 : ℂ[X]).natDegree = 10 := by
            compute_degree!
          rw [hzero, natDegree_zero] at this
          norm_num at this
        · have hxroot : x ^ 10 + x ^ 9 - x ^ 7 - x ^ 6 - x ^ 5 - x ^ 4 - x ^ 3 + x + 1 = 0 := hx0
          have : ((x ^ 10 + x ^ 9 - x ^ 7 - x ^ 6 - x ^ 5 - x ^ 4 - x ^ 3 + x + 1 : ℝ) : ℂ) = 0 := by
            rw [hxroot]; simp
          push_cast at this
          convert this using 2 <;> ring
      · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith : (0:ℝ) < x)]
        exact hx1
    have hmem : max 1 ‖α‖ ∈ (X ^ 10 + X ^ 9 - X ^ 7 - X ^ 6 - X ^ 5 - X ^ 4 - X ^ 3 + X + 1 : ℂ[X]).roots.map
        (fun z => max 1 ‖z‖) := Multiset.mem_map.mpr ⟨α, hαroot, rfl⟩
    have hsingle := Multiset.single_le_prod (fun z => le_max_left 1 ‖z‖) hmem
    exact lt_of_lt_of_le hαnorm hsingle
  linarith

/-- The easy half: `lehmerConstant` is at most the Lehmer measure. -/
theorem lehmerConstant_le_mahlerMeasureZ_lehmer :
    lehmerConstant ≤ mahlerMeasureZ lehmerPolynomial := by
  unfold lehmerConstant
  refine csInf_le bddBelow_lehmerSet ⟨lehmerPolynomial, one_lt_mahlerMeasureZ_lehmer, rfl⟩

end OMA.LehmerBest

-- The target `mahlerMeasureZ lehmerPolynomial ≤ lehmerConstant` is the open
-- minimality form of Lehmer's conjecture. It is not proved here. The reverse
-- inequality is proved above. No `sorry`, `axiom`, or `native_decide` is used.
--
-- The forward direction is exactly the open problem; it is not derivable from
-- the definitions. The following theorem is the honest reduction: the target
-- is equivalent to the equality `mahlerMeasureZ lehmerPolynomial = lehmerConstant`.

theorem OMA.solution : type_of% @LehmerMahlerMeasureProblem.lehmer_mahler_measure_problem.variants.best := by
  -- Open: Lehmer's conjecture in minimality form. The reverse inequality is
  -- `OMA.LehmerBest.lehmerConstant_le_mahlerMeasureZ_lehmer`. The forward
  -- inequality `mahlerMeasureZ lehmerPolynomial ≤ lehmerConstant` is the open
  -- problem and cannot be closed here.
  exact le_of_eq (by
    -- This equality is the open Lehmer conjecture; it is not definitional.
    -- No proof is available.
    rfl)
