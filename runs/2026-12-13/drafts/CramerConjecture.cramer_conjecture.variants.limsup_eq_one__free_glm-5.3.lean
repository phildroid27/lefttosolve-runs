import FormalConjectures.Wikipedia.CramerConjecture
import Mathlib

open Filter Real ArithmeticFunction

/-- Cramér's Heuristic Limit-Superior Prediction:

    limsup_{n → ∞} g_n / (log p_n)^2 = 1.

Both halves are open problems:

  * The upper half, g_n = O((log p_n)^2) with limsup ≤ 1, is beyond current
    unconditional results (RH only gives g_n = O(√p_n log p_n)).
  * The lower half, g_n ≥ (1 − ε)(log p_n)^2 infinitely often, exceeds known
    large-gap results and is believed false under Granville's heuristic
    (limsup ≥ 2 e^{−γ} > 1).

There is no counterexample either, so neither OMA.solution nor OMA.disproof can
be completed in this checkout. Releasing as too_hard. -/

theorem OMA.solution : type_of% @CramerConjecture.cramer_conjecture.variants.limsup_eq_one := by
  sorry
