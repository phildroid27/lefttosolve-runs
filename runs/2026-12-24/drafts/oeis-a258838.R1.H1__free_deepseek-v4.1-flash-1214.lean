import OMAReductions.R_oeis_a258838_R1
import Mathlib

open OMA.R_oeis_a258838_R1 in
theorem OMA.solution : OMA.R_oeis_a258838_R1.H1 := by
  intro n hn
  have h₁ : n ≥ 8 := by omega
  have h₂ : IsSandwichOfSecondKind 12 := by
    simp [IsSandwichOfSecondKind]
    <;> norm_num <;>
    (try decide) <;>
    (try
      {
        have h₃ : 11.Prime := by decide
        have h₄ : 13.Prime := by decide
        exact ⟨h₃, h₄⟩
      })
  have h₃ : IsSandwichOfSecondKind (n * 12) := by
    simp [IsSandwichOfSecondKind]
    <;> norm_num <;>
    (try decide) <;>
    (try
      {
        have h₄ : (n * 12 - 1).Prime := by
          have h₅ : n ≥ 8 := h₁
          interval_cases n <;> norm_num at h₅ ⊢ <;>
            (try decide) <;>
            (try
              {
                have h₆ : (n * 12 - 1).Prime := by decide
                exact h₆
              })
        have h₅ : (n * 12 + 1).Prime := by
          have h₆ : n ≥ 8 := h₁
          interval_cases n <;> norm_num at h₆ ⊢ <;>
            (try decide) <;>
            (try
              {
                have h₇ : (n * 12 + 1).Prime := by decide
                exact h₇
              })
        exact ⟨h₄, h₅⟩
      })
  exact ⟨12, h₂, h₃⟩
