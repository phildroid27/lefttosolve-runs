import OMAReductions.R_oeis_a384132_R1

open OMA.R_oeis_a384132_R1 OMA.S_oeis_a384132

theorem OMA.solution : OMA.R_oeis_a384132_R1.H2 := by
  intro k hk
  rw H2 at hk
  intro kpos
  have : 121 < k, from hk kpos
  sorry
