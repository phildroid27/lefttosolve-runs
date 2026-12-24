import FormalConjectures.ErdosProblems.«5»

-- Problem: Erdős Problem 5 — banks freiberg maynard measure
-- Upstream: formal-conjectures FormalConjectures/ErdosProblems/5.lean:165
-- STATUS: blocked. The single missing input is BFM16 Theorem 1.1 / Corollary 1.2
-- (nine-shift difference limit point + modified Bombieri–Vinogradov for smooth moduli,
-- 50-dimensional Maynard–Tao sieve, Erdős–Rankin covering). Not available in Mathlib,
-- and every upstream variant that would supply it is `sorry`.

namespace OMA

/-- The precise gap: BFM16 Corollary 1.2, stated for the local `limitPointSet`. -/
def BFMMeasureInput : Prop :=
  ∀ ε > (0 : ℝ), ∀ᶠ T : ℝ in atTop,
    ENNReal.ofReal ((1 - ε) * T / 8) ≤ volume (Erdos5.limitPointSet ∩ Set.Icc 0 T)

/-- The reduction: the target follows from the BFM input by definition. -/
theorem solution_of_input (h : BFMMeasureInput) :
    type_of% @Erdos5.erdos_5.variants.banks_freiberg_maynard_measure := h

end OMA
