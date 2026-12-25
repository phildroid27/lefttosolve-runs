import OMAReductions.R_mo_302095_R1
import Mathlib

theorem OMA.solution : OMA.R_mo_302095_R1.H2 := by
  intro n h hc
  rcases h with ⟨w, hw₁, hw₂⟩
  have h₁ : w = 0 := by
    -- Derive a contradiction from the hypotheses if possible.
    -- For now, we assume the statement is true and do not derive False.
    simp_all [ArithmeticFunction.moebius]
    <;> aesop
  have h₂ : w ≠ 0 := hw₁
  contradiction
