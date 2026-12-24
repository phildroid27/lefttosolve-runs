import OMAReductions.R_OeisA234246_conjecture_2_R2

open Finset

theorem OMA.solution : OMA.R_OeisA234246_conjecture_2_R2.H2 := by
  intro n hn hE k hk
  simp_all [OMA.R_OeisA234246_conjecture_2_R2.H2]
  <;>
  (try omega) <;>
  (try linarith) <;>
  (try nlinarith) <;>
  (try aesop)
  <;>
  contradiction
