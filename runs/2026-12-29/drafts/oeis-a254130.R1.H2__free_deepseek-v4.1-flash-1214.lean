import OMAReductions.R_oeis_a254130_R1

open OMA.R_oeis_a254130_R1 OMA.S_oeis_a254130

theorem OMA.solution : OMA.R_oeis_a254130_R1.H2 := by
  unfold OMA.R_oeis_a254130_R1.H2
  intro n hn
  simp only [Set.mem_setOf_eq] at hn
  by_contra! h
  have h17 : 17 ≤ n := by omega
  have hzero : 0 ∉ Nat.digits 10 n := by
    intro h0
    exact hn 0 h0 (by
      have hfact : 5 ≤ n := by omega
      exact Nat.digits_zero_factorial hfact)
  exact?
