import OMAReductions.R_Erdos1029_erdos_1029_R3
import Mathlib

/-!
# Erdos1029.erdos_1029.R3.H1 — status of the provable part

The target asks for `∃ δ > 0` with `(Real.sqrt (Real.sqrt 2) + δ) * R(k,k) ≤ R(k+1,k)`
eventually. No such uniform gap is known; this is open. The lemmas below are the
unconditional facts Mathlib supports: positivity of the diagonal Ramsey number,
monotonicity in the first argument, and the resulting lower bound `1` on the ratio.
-/

namespace Erdos1029R3Facts

open SimpleGraph

/-- The diagonal Ramsey number is positive for `k ≥ 1`. -/
theorem diag_pos {k : ℕ} (hk : 1 ≤ k) : 0 < classicalRamsey k k := by
  have hle : k ≤ classicalRamsey k k :=
    OMA.R_Erdos1029_erdos_1029_R3.le_classicalRamsey_diag hk
  omega

/-- Monotonicity in the first argument: `R(k,k) ≤ R(k+1,k)`. -/
theorem diag_le_succ {k : ℕ} (hk : 1 ≤ k) :
    classicalRamsey k k ≤ classicalRamsey (k + 1) k := by
  exact OMA.R_Erdos1029_erdos_1029_R3.classicalRamsey_mono_left (Nat.le_succ k)

/-- The ratio `R(k+1,k)/R(k,k)` is at least `1`. -/
theorem one_le_ratio {k : ℕ} (hk : 1 ≤ k) :
    (1 : ℝ) ≤ (classicalRamsey (k + 1) k : ℝ) / (classicalRamsey k k : ℝ) := by
  have hpos : (0 : ℝ) < (classicalRamsey k k : ℝ) := by
    exact_mod_cast diag_pos hk
  rw [le_div_iff₀ hpos]
  have h := diag_le_succ hk
  have h' : (classicalRamsey k k : ℝ) ≤ (classicalRamsey (k + 1) k : ℝ) := by
    exact_mod_cast h
  linarith

end Erdos1029R3Facts
