import OMAReductions.R_oeis_a082467_R1

open OMA.R_oeis_a082467_R1 OMA.S_oeis_a082467

theorem OMA.solution : OMA.R_oeis_a082467_R1.H2 := by
  intro n hn h1003
  intro k hk
  have : 0 < k ∧ k < n ∧ Nat.Prime (n - k) ∧ Nat.Prime (n + k), sorry
