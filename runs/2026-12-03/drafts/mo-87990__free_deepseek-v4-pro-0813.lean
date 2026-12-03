import OMAStatements.S_mo_87990
import Mathlib

open OMA.S_mo_87990

theorem OMA.solution : type_of% @OMA.S_mo_87990.main := by
  intro q hq os hos hpos
  have h : ∃ (c : ℝ), 0 < c ∧ ∀ y, marginal q os y = c * proposed q 0 os y := by sorry
  sorry
