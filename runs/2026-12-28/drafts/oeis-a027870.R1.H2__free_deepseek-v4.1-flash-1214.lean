import OMAReductions.R_oeis_a027870_R1

open OMA.R_oeis_a027870_R1 Finset OMA.S_oeis_a027870

theorem OMA.solution : OMA.R_oeis_a027870_R1.H2 := by
  intro x
  use 0
  intro t hT
  dsimp only [OMA.R_oeis_a027870_R1.H2]
  intro n hn
  simpa [OMA.R_oeis_a027870_R1.H2] using hn
