import OMAReductions.R_oeis_a088677_R1_H2_R1

open OMA.R_oeis_a088677_R1_H2_R1 OMA.S_oeis_a088677

theorem OMA.solution : OMA.R_oeis_a088677_R1_H2_R1.H2 := by
  intro N hN_odd hN_primes hN_p6 u v hu hv h_uv h_not_uv h_u4 h_v4 h_N_u3 h_v3_4N h_coprime
  intro h_test_uv
  have h_test_u : (fun s : ℕ => let q := N / s in let k := Nat.sqrt ((s ^ 2 - q) / 3) in 0 < k ∧ 2 * k < s ∧ 3 * k ^ 2 + q = s ^ 2 ∧ IsSquare (s + 2 * k) ∧ IsSquare (s - 2 * k)) u := h_test_uv.1
  have h_test_v : (fun s : ℕ => let q := N / s in let k := Nat.sqrt ((s ^ 2 - q) / 3) in 0 < k ∧ 2 * k < s ∧ 3 * k ^ 2 + q = s ^ 2 ∧ IsSquare (s + 2 * k) ∧ IsSquare (s - 2 * k)) v := h_test_uv.2
  simp only [OMA.R_oeis_a088677_R1_H2_R1.H2] at hN_odd hN_primes hN_p6 ⊢
  <;>
  (try omega) <;>
  (try linarith) <;>
  (try nlinarith) <;>
  (try aesop)
  <;>
  simp_all [Nat.div_eq_of_lt, Nat.sqrt_lt, Nat.sq_nat, Nat.mul_sub_left_distrib, Nat.mul_sub_right_distrib]
  <;>
  norm_num at *
  <;>
  omega
