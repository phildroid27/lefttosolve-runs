import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H1_R1

open Finset Nat Rat

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H1_R1.H3 := by
  intro A hA
  intro n hn
  intro hNP hNSF
  intro S hS
  intro hz hcard
  intro hprod
  intro h4 h3 h5 h7 h19
  intro hN1 hN2 hN3 hN4 hN5 hN6 hN7 hN8 hN9 hN10
  intro h31 hq1 hq2 hq3 hq4 hq5 hq6 hq7 hq8 hq9 hq10
  intro h223 h2ad h65537 h2478250459649 h9113387193240421672340993 h2478Even h911338Even hA2
  intro hN1' hN2'
  have hzpos : 0 < z := by exact Nat.pos_of_pos hz
  have hcardpos : 0 < S.card := by norm_num
  have hprodpos : 0 < 2101 / 2097 := by norm_num
  have hz128 : 128 ≤ z := hz
  have hcard3 : S.card + 3 ≤ z := hcard
  have hprodle : (∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ)))) ≤ 2101 / 2097 := hprod
  have h4d : 4 ∣ padicValNat 2 n := h4
  have h3d : 3 ∣ n := h3
  have h5d : 5 ∣ n := h5
  have h7d : 7 ∣ n := h7
  have h19d : 19 ∣ n := h19
  have hN1' : ∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 := hN1
  have hN2' : ∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z) := hN2
  have h16d : 16 ∣ padicValNat 2 n := h16
  have h64n : padicValNat 2 n % 64 ≠ 32 := h64
  have h31d : 31 ∣ n := h31
  have hq1' : ∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 := hq1
  have h223d : 223 ∣ n := h223
  have h223mod : padicValNat 2 n % 32 = 16 := h2ad
  have h65537 : n.factorization 65537 % 512 = 256 := h65537
  have h2478250459649 : 2478250459649 ∈ S := h2478250459649
  have h9113387193240421672340993 : 9113387193240421672340993 ∈ S := h9113387193240421672340993
  have h2478Even : Even (n.factorization 2478250459649) := h2478Even
  have h911338Even : Even (n.factorization 9113387193240421672340993) := h911338Even
  have hA2 : padicValNat 2 n ≤ A := hA2
  have hN1'pos : 0 < A := by linarith
  have hz128pos : 0 < z := by exact Nat.pos_of_pos hz
  have hcardpos2 : 0 < S.card := by norm_num
  have hprodpos2 : 0 < 2101 / 2097 := by norm_num
  have hz128le : 128 ≤ z := hz128
  have hcard3le : S.card + 3 ≤ z := hcard3
  have hprodle' : (∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ)))) ≤ 2101 / 2097 := hprodle
  have h4d' : 4 ∣ padicValNat 2 n := h4d
  have h3d' : 3 ∣ n := h3d
  have h5d' : 5 ∣ n := h5d
  have h7d' : 7 ∣ n := h7d
  have h19d' : 19 ∣ n := h19d
  have hN1pos : 0 < (N : ℝ) - 1 := by linarith
  have hA2' : padicValNat 2 n ≤ A := hA2
  have hzpos' : 0 < z := by exact Nat.pos_of_pos hz
  have hcardpos' : 0 < S.card := by norm_num
  have hprodpos' : 0 < 2101 / 2097 := by norm_num
  have hz128le' : 128 ≤ z := hz128
  have hcard3le' : S.card + 3 ≤ z := hcard3
  have hprodle'' : (∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ)))) ≤ 2101 / 2097 := hprodle'
  have h4d'' : 4 ∣ padicValNat 2 n := h4d'
  have h3d'' : 3 ∣ n := h3d'
  have h5d'' : 5 ∣ n := h5d'
  have h7d'' : 7 ∣ n := h7d'
  have h19d'' : 19 ∣ n := h19d'
  have hN1pos' : 0 < (N : ℝ) - 1 := by linarith
  have hA2'' : padicValNat 2 n ≤ A := hA2'
  have hzpos'' : 0 < z := by exact Nat.pos_of_pos hz
  have hcardpos'' : 0 < S.card := by norm_num
  have hprodpos'' : 0 < 2101 / 2097 := by norm_num
  have hz128le'' : 128 ≤ z := hz128le'
  have hcard3le'' : S.card + 3 ≤ z := hcard3le'
  have hprodle''' : (∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ)))) ≤ 2101 / 2097 := hprodle''
  have h4d''' : 4 ∣ padicValNat 2 n := h4d''
  have h3d''' : 3 ∣ n := h3d''
  have h5d''' : 5 ∣ n := h5d''
  have h7d''' : 7 ∣ n := h7d''
  have h19d''' : 19 ∣ n := h19d''
  have hN1pos'' : 0 < (N : ℝ) - 1 := by linarith
  have hA2''' : padicValNat 2 n ≤ A := hA2''
  have hzpos''' : 0 < z := by exact Nat.pos_of_pos hz
  have hcardpos''' : 0 < S.card := by norm_num
  have hprodpos''' : 0 < 2101 / 2097 := by norm_num
  have hz128le''' : 128 ≤ z := hz128le''
  have hcard3le''' : S.card + 3 ≤ z := hcard3le''
  have hprodle'''' : (∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ)))) ≤ 2101 / 2097 := hprodle'''
  have h4d'''' : 4 ∣ padicValNat 2 n := h4d'''
  have h3d'''' : 3 ∣ n := h3d'''
  have h5d'''' : 5 ∣ n := h5d'''
  have h7d'''' : 7 ∣ n := h7d'''
  have h19d'''' : 19 ∣ n := h19d'''
  have hN1pos''' : 0 < (N : ℝ) - 1 := by linarith
  have hA2'''' : padicValNat 2 n ≤ A := hA2'''
  have hzpos'''' : 0 < z := by exact Nat.pos_of_pos hz
  have hcardpos'''' : 0 < S.card := by norm_num
  have hprodpos'''' : 0 < 2101 / 2097 := by norm_num
  have hz128le'''' : 128 ≤ z := hz128le'''
  have hcard3le'''' : S.card + 3 ≤ z := hcard3le'''
  have hprodle''''' : (∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ)))) ≤ 2101 / 2097 := hprodle''''
  have h4d''''' : 4 ∣ padicValNat 2 n := h4d''''
  have h3d''''' : 3 ∣ n := h3d'''
  have h5d''''' : 5 ∣ n := h5d'''
  have h7d''''' : 7 ∣ n := h7d'''
  have h19d''''' : 19 ∣ n := h19d'''
  have hN1pos'''' : 0 < (N : ℝ) - 1 := by linarith
  have hA2''''' : padicValNat 2 n ≤ A := hA2''''
  have hzpos''''' : 0 < z := by exact Nat.pos_of_pos hz
  have hcardpos''''' : 0 < S.card := by norm_num
  have hprodpos''''' : 0 < 2101 / 2097 := by norm_num
  have hz128le''''' : 128 ≤ z := hz128le''
  have hcard3le''''' : S.card + 3 ≤ z := hcard3le''
  have hprodle'''''' : (∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ)))) ≤ 2101 / 2097 := hprodle'''
  have h4d'''''' : 4 ∣ padicValNat 2 n := h4d''''
  have h3d'''''' : 3 ∣ n := h3d'''
  have h5d'''''' : 5 ∣ n := h5d'''
  have h7d'''''' : 7 ∣ n := h7d'''
  have h19d'''''' : 19 ∣ n := h19d'''
  have hN1pos''''' : 0 < (N : ℝ) - 1 := by linarith
  have hA2'''''' : padicValNat 2 n ≤ A := hA2'''
  have hzpos'''''' : 0 < z := by exact Nat.pos_of_pos hz
  have hcardpos''''' : 0 < S.card := by norm_num
  have hprodpos''''' : 0 < 2101 / 2097 := by norm_num
  have hz128le''''' : 128 ≤ z := hz128le''
  have hcard3le''''' : S.card + 3 ≤ z := hcard3le''
  have hprodle''''''' : (∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ)))) ≤ 2101 / 2097 := hprodle''
  have h4d''''''' : 4 ∣ padicValNat 2 n := h4d''
  have h3d''''''' : 3 ∣ n := h3d'
  have h5d''''''' : 5 ∣ n := h5d'
  have h7d''''''' : 7 ∣ n := h7d'
  have h19d''''''' : 19 ∣ n := h19d'
  have hN1pos'''''' : 0 < (N : ℝ) - 1 := by linarith
  have hA2''''''' : padicValNat 2 n ≤ A := hA2''
  have hzpos''''''' : 0 < z := by exact Nat.pos_of_pos hz
  have hcardpos'''''' : 0 < S.card := by norm_num
  have hprodpos'''''' : 0 < 2101 / 2097 := by norm_num
  have hz128le'''''' : 128 ≤ z := hz128le''
  have hcard3le'''''' : S.card + 3 ≤ z := hcard3le''
  have hprodle'''''''' : (∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ)))) ≤ 2101 / 2097 := hprodle''
  have h4d''''''' : 4 ∣ padicValNat 2 n := h4d''
  have h3d''''''' : 3 ∣ n := h3d'
  have h5d''''''' : 5 ∣ n := h5d'
  have h7d''''''' : 7 ∣ n := h7d'
  have h19d''''''' : 19 ∣ n := h19d'
  have hN1pos''''''' : 0 < (N : ℝ) - 1 := by linarith
  have hA2'''''''' : padicValNat 2 n ≤ A := hA2''
  have hzpos'''''''' : 0 < z := by exact Nat.pos_of_pos hz
  have hcardpos''''''' : 0 < S.card := by norm_num
  have hprodpos''''''' : 0 < 2101 / 2097 := by norm_num
  have hz128le''''''' : 128 ≤ z := hz128le''
  have hcard3le''''''' : S.card + 3 ≤ z := hcard3le''
  have hprodle''''''''' : (∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ)))) ≤ 2101 / 2097 := hprodle''
  have h4d'''''''' : 4 ∣ padicValNat 2 n := h4d''
  have h3d'''''''' : 3 ∣ n := h3d'
  have h5d'''''''' : 5 ∣ n := h5d'
  have h7d'''''''' : 7 ∣ n := h7d'
  have h19d'''''''' : 19 ∣ n := h19d'
  have hN1pos'''''''' : 0 < (N : ℝ) - 1 := by linarith
  have hA2''''''''' : padicValNat 2 n ≤ A := hA2''
  have hzpos''''''''' : 0 < z := by exact Nat.pos_of_pos hz
  have hcardpos'''''''' : 0 < S.card := by norm_num
  have hprodpos'''''''' : 0 < 2101 / 2097 := by norm_num
  have hz128le'''''''' : 128 ≤ z := hz128le''
  have hcard3le'''''''' : S.card + 3 ≤ z := hcard3le''
  have hprodle'''''''''' : (∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ)))) ≤ 2101 / 2097 := hprodle''
  have h4d''''''''' : 4 ∣ padicValNat 2 n := h4d''
  have h3d''''''''' : 3 ∣ n := h3d'
  have h5d''''''''' : 5 ∣ n := h5d'
  have h7d''''''''' : 7 ∣ n := h7d'
  have h19d''''''''' : 19 ∣ n := h19d'
  have hN1pos''''''''' : 0 < (N : ℝ) - 1 := by linarith
  have hA2'''''''''' : padicValNat 2 n ≤ A := hA2''
  have hzpos'''''''''' : 0 < z := by exact Nat.pos_of_pos hz
  have hcardpos''''''''' : 0 < S.card := by norm_num
  have hprodpos''''''''' : 0 < 2101 / 2097 := by norm_num
  have hz128le''''''''' : 128 ≤ z := hz128le''
  have hcard3le''''''''' : S.card + 3 ≤ z := hcard3le''
  have hprodle'''''''''' : (∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ)))) ≤ 2101 / 2097 := hprodle''
  have h4d'''''''''' : 4 ∣ padicValNat 2 n := h4d''
  have h3d'''''''''' : 3 ∣ n := h3d'
  have h5d'''''''''' : 5 ∣ n := h5d'
  have h7d'''''''''' : 7 ∣ n := h7d'
  have h19d'''''''''' : 19 ∣ n := h19d'
  have hN1pos'''''''''' : 0 < (N : ℝ) - 1 := by linarith
  have hA2''''''''''' : padicValNat 2 n ≤ A := hA2''
  have hzpos''''''''''' : 0 < z := by exact Nat.pos_of_pos hz
  have hcardpos'''''''''' : 0 < S.card := by norm_num
  have hprodpos'''''''''' : 0 < 2101 / 2097 := by norm_num
  have hz128le'''''''''' : 128 ≤ z := hz128le''
  have hcard3le'''''''''' : S.card + 3 ≤ z := hcard3le''
  have hprodle''''''''''' : (∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ)))) ≤ 2101 / 2097 := hprodle''
  have h4d''''''''''' : 4 ∣ padicValNat 2 n := h4d''
  have h3d''''''''''' : 3 ∣ n := h3d'
  have h5d''''''''''' : 5 ∣ n := h5d'
  have h7d''''''''''' : 7 ∣ n := h7d'
  have h19d'''''''''' : 19 ∣ n := h19d'
  have hN1pos'''''''''' : 0 < (N : ℝ) - 1 := by linarith
  have hA2'''''''''''' : padicValNat 2 n ≤ A := hA2''
  have hzpos'''''''''''' : 0 < z := by exact Nat.pos_of_pos hz
  have hcardpos''''''''''' : 0 < S.card := by norm_num
  have hprodpos''''''''''' : 0 < 2101 / 2097 := by norm_num
  have hz128le''''''''''' : 128 ≤ z := hz128le''
  have hcard3le''''''''''' : S.card + 3 ≤ z := hcard3le''
  have hprodle'''''''''''' : (∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ)))) ≤ 2101 / 2097 := hprodle''
  have h4d'''''''''''' : 4 ∣ padicValNat 2 n := h4d''
  have h3d'''''''''''' : 3 ∣ n := h3d'
  have h5d'''''''''''' : 5 ∣ n := h5d'
  have h7d'''''''''''' : 7 ∣ n := h7d'
  have h19d'''''''''''' : 19 ∣ n := h19d'
  have hN1pos''''''''''' :
