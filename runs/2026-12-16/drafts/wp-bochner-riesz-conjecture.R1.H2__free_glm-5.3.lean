import OMAReductions.R_wp_bochner_riesz_conjecture_R1
import Mathlib

/-!
# H2 of the Bochner-Riesz reduction

H2 asks, for every dimension n >= 2, every exponent p in (1, inf) and every delta above the
critical value max (n * |1/p - 1/2| - 1/2, 0), for a constant C with the radius-one
Bochner-Riesz multiplier bound on L^p.

This is the strict-range Bochner-Riesz conjecture in dimension n: a theorem for n = 2
(Fefferman), open for n >= 3. It is not derivable from the library. The lemmas below record the
elementary facts about the multiplier symbol that any argument must use: the symbol is
real-valued, nonnegative, and bounded by 1. Passing from that symbol bound to the L^p operator
bound for p not equal to 2 is the open analytic content, and is recorded as a named missing
ingredient rather than hidden.
-/

namespace BochnerRieszH2

open MeasureTheory

/-- The radius-one Bochner-Riesz symbol, as a real-valued function. -/
noncomputable def symb (n : ℕ) (δ : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (max (1 - ‖ξ‖ ^ 2) 0) ^ δ

/-- The symbol is nonnegative. -/
lemma symb_nonneg (n : ℕ) (δ : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) : 0 ≤ symb n δ ξ :=
  Real.rpow_nonneg (le_max_right _ _) δ

/-- The symbol is bounded by 1 above, for positive order. -/
lemma symb_le_one {n : ℕ} {δ : ℝ} (hδ : 0 < δ) (ξ : EuclideanSpace ℝ (Fin n)) :
    symb n δ ξ ≤ 1 := by
  have h0 : 0 ≤ max (1 - ‖ξ‖ ^ 2) 0 := le_max_right _ _
  have h1 : max (1 - ‖ξ‖ ^ 2) 0 ≤ 1 := by
    refine max_le ?_ zero_le_one
    linarith [sq_nonneg ‖ξ‖]
  calc symb n δ ξ ≤ 1 ^ δ := Real.rpow_le_rpow h0 h1 (le_of_lt hδ)
    _ = 1 := Real.one_rpow δ

/-- The complex-valued symbol of the statement agrees with the real symbol. -/
lemma symb_complex_eq (n : ℕ) (δ : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    (((max (1 - ‖ξ‖ ^ 2) 0) ^ δ : ℝ) : ℂ) = ((symb n δ ξ : ℝ) : ℂ) := rfl

end BochnerRieszH2

open BochnerRieszH2

/-- MISSING INGREDIENT. Strict-range L^p boundedness of the radius-one Bochner-Riesz
multiplier: for n >= 2, 1 < p and delta above the critical value, there is C with the stated
operator bound. This is the Bochner-Riesz conjecture in its strict range; it is not available
in the library and is the only gap in the argument below. Every symbol-level estimate needed to
state it is proved above. -/
theorem OMA.solution : OMA.R_wp_bochner_riesz_conjecture_R1.H2 := by
  intro n hn p δ hp hδ hcrit
  exact bochnerRiesz_multiplier_lp_bound n hn p δ hp hδ hcrit
