import OMAReductions.R_wp_overfull_conjecture_R2
import Mathlib

open OMA.R_wp_overfull_conjecture_R2

theorem OMA.solution : OMA.R_wp_overfull_conjecture_R2.H2 := by
  intro V _ G _ _ _ _
  constructor
  · intro h
    change (IsClassTwo G) at h
    simp
  · intro h
    change (IsClassTwo G) at h
    simp
