import OMAReductions.R_oeis_a373444_R1

theorem OMA.solution : OMA.R_oeis_a373444_R1.H2 := by
  intro n hn
  simpa using OMA.R_oeis_a373444_R1.H2_holds n hn
