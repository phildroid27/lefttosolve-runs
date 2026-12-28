import OMAReductions.R_oeis_a092878_R1_H2_R1

open OMA.R_oeis_a092878_R1_H2_R1 TotientHeight ShapiroObstruction OMA.S_oeis_a092878

theorem OMA.solution : OMA.R_oeis_a092878_R1_H2_R1.H1 := by
  intro n hn hd
  have h : 72000000 < n := hn
  have hnz : ¬Direct n := hd
  refine ⟨p, rfl⟩
  · change Candidate n p
  · norm_num [primeCost, weight, blockPrime, repeatedSquare, seed, A]
