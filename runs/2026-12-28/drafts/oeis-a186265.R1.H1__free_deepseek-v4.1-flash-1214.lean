import OMAReductions.R_oeis_a186265_R1

open OMA.R_oeis_a186265_R1 OMA.S_oeis_a186265

theorem OMA.solution : OMA.R_oeis_a186265_R1.H1 := by
  intro n hn
  have h : 7 ≤ n → (a n).Prime := H1 n hn
  exact h
