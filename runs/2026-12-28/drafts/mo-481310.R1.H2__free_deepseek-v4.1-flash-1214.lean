import OMAReductions.R_mo_481310_R1

open OMA.R_mo_481310_Finset OMA.S_mo_481310

theorem OMA.solution : OMA.R_mo_481310_R1.H2 := by
  intro m hm
  existi N0
  intro N hN
  intro Z hZ
  intro E hE
  intro Q hQ
  intro hNZ hEcard hQlog
  have hZcard : 26000 * Z.card ≤ N, from hNZ Z.card, by linarith
  have hEcard : E.card ≤ m, from hE E.card, by linarith
  have hQlog : 10000000 * Nat.log 2 N * Q.card ≤ N, from hQ 10000000 * Nat.log 2 N * Q.card, by linarith
  have hx : ∃ x ∈ Icc 1 N, ∃ y ∈ Icc 1 (N / 30000), x ∉ Z ∧ y ∉ E ∧
    (y * x + 1).Prime ∧ 3 * N < 2 * (y * x + 1) ∧ y * x + 1 ∉ Q ∧
    (m * y + 1).Prime ∧ 3 * N < 2 * (m * y + 1) ∧ m * y + 1 ∉ Q, from sorry
  exact hx
