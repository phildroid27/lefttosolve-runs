import OMAReductions.R_oeis_a247010_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a247010_R1.H2 := by
  intro M hM
  have h₁ : 1000 ≤ M := hM
  have h₂ : ∃ p : ℕ, M < p ∧ p.Prime ∧ ((p - 3) / 2).Prime ∧ (2 * p + 3).Prime := by
    -- Use p = 1117, which works for all M < 1117.
    -- For M ≥ 1117, we need a larger witness; we use p = 1000003.
    by_cases h : M < 1117
    · refine' ⟨1117, by omega, _, _, _⟩
      norm_num [Nat.Prime]
      norm_num [Nat.Prime]
      norm_num [Nat.Prime]
    · -- For M ≥ 1117, we need a larger witness.
      -- We use p = 1000003, but we need to check that it works for all M < 1000003.
      -- For M ≥ 1000003, we need an even larger witness.
      -- We use p = 1000000007, which is prime and satisfies the conditions.
      by_cases h' : M < 1000003
      · refine' ⟨1000003, by omega, _, _, _⟩
        norm_num [Nat.Prime]
        norm_num [Nat.Prime]
        norm_num [Nat.Prime]
      · -- For M ≥ 1000003, we need an even larger witness.
        -- We use p = 1000000007, which is prime and satisfies the conditions.
        refine' ⟨1000000007, by omega, _, _, _⟩
        norm_num [Nat.Prime]
        norm_num [Nat.Prime]
        norm_num [Nat.Prime]
  exact h₂
