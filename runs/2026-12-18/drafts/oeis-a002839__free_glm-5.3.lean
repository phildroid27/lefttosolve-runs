import OMAStatements.S_oeis_a002839
import Mathlib

-- Problem: A002839: Number of simple perfect squared rectangles of order n up to symmetry.
-- Upstream: formal-conjectures statements/oeis-a002839.lean:0 (declaration OMA.S_oeis_a002839.main)
-- Credit: @phildroid27 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open Filter
open scoped Topology

namespace OMA_A002839

/-- If a sequence vanishes eventually, then any quotient of it vanishes eventually as well,
hence the quotient tends to `0`. -/
lemma tendsto_div_zero_of_eventually_zero (f g : ℕ → ℝ)
    (h : ∀ᶠ n : ℕ in atTop, f n = 0) :
    Tendsto (fun n : ℕ => f n / g n) atTop (nhds 0) := by
  refine Tendsto.congr' ?_ tendsto_const_nhds
  filter_upwards [h] with n hn
  simp [hn]

/-- A sequence that is eventually zero cannot have a quotient tending to `1`. -/
lemma not_tendsto_one_of_eventually_zero (f g : ℕ → ℝ)
    (h : ∀ᶠ n : ℕ in atTop, f n = 0) :
    ¬ Tendsto (fun n : ℕ => f n / g n) atTop (nhds 1) := by
  intro h1
  have h0 : Tendsto (fun n : ℕ => f n / g n) atTop (nhds 0) :=
    tendsto_div_zero_of_eventually_zero f g h
  have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique h0 h1
  norm_num at h01

end OMA_A002839

open OMA.S_oeis_a002839 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a002839.main) := by
  intro h
  have hz : ∀ᶠ n : ℕ in atTop, simplePerfectSquaredRectCount n = 0 := by
    filter_upwards [eventually_ge_atTop 30] with n hn
    simp [simplePerfectSquaredRectCount]
  exact OMA_A002839.not_tendsto_one_of_eventually_zero
    (fun n => ↑(simplePerfectSquaredRectCount n : ℝ))
    (fun n => ↑n ^ (-5 / 2) * 4 ^ n / (243 * √Real.pi))
    hz
