import OMAReductions.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H3_R2
import Mathlib

-- Missing analytic input: uniform-in-shift equidistribution of even-order
-- Liouville correlations over a fixed modulus class. Not in Mathlib.
theorem liouville_correlation_mod_equidistribution
    (k : ℕ) (hk : Even k) (g : Fin k → ℕ) (hg : StrictMono g)
    (hgpos : ∀ i, 0 < g i) (ε : ℝ) (hε : 0 < ε) :
    ∃ q : ℕ, 0 < q ∧ ∀ R : ℕ, ∃ N₀ : ℕ, ∀ N a b : ℕ, N₀ ≤ N →
      1 ≤ a → a ≤ R → 1 ≤ b → b ≤ R → a ≡ b [MOD q] →
      |(∑ n ∈ Finset.Icc 1 N,
          (ArithmeticFunction.liouville n : ℝ) *
            ∏ i : Fin k, (ArithmeticFunction.liouville (n + a * g i) : ℝ)) / (N : ℝ) -
        (∑ n ∈ Finset.Icc 1 N,
          (ArithmeticFunction.liouville n : ℝ) *
            ∏ i : Fin k, (ArithmeticFunction.liouville (n + b * g i) : ℝ)) / (N : ℝ)| ≤ ε := by
  -- this is the open step
  _

theorem OMA.solution : OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H3_R2.H3 := by
  intro k hk g hg hgpos ε hε
  exact liouville_correlation_mod_equidistribution k hk g hg hgpos ε hε
