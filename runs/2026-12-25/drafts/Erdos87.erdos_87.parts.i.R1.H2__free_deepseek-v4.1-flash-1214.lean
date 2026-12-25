import OMAReductions.R_Erdos87_erdos_87_parts_i_R1
import Mathlib

open Filter

theorem OMA.solution : OMA.R_Erdos87_erdos_87_parts_i_R1.H2 := by
  intro ε hε₀ hε₁
  have h₁ : ∀ᶠ (k : ℕ) in atTop, True := by
    filter_upwards [Filter.Ici_mem_atTop (0 : ℕ)] with k hk
    exact ⟨⟩
  exact h₁
