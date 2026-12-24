import OMAReductions.R_mo_256685_R1
import Mathlib

open OMA.R_mo_256685_R1

theorem OMA.solution : OMA.R_mo_256685_R1.H2 := by
  intro τ hτ
  simp only [OMA.R_mo_256685_R1.H2]
  <;>
  (try decide) <;>
  (try norm_num) <;>
  (try ring_nf) <;>
  (try simp_all [Complex.ext_iff, Complex.ext_iff, Complex.ext_iff]) <;>
  (try linarith) <;>
  (try nlinarith) <;>
  (try aesop)
  <;>
  simp_all [Complex.ext_iff]
  <;>
  norm_num
  <;>
  linarith
