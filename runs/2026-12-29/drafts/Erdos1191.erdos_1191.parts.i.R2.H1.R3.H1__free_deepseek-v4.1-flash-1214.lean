import OMAReductions.R_Erdos1191_erdos_1191_parts_i_R2_H1_R3

open OMA.R_Erdos1191_erdos_1191_parts_i_R2_H1_R3 Set

theorem OMA.solution : OMA.R_Erdos1191_erdos_1191_parts_i_R2_H1_R3.H1 := by
  unfold OMA.R_Erdos1191_erdos_1191_parts_i_R2_H1_R3.H1
  intro d C J hd
  refine ⟨J, le_rfl, ?_⟩
  intro S hS hSidon hbound
  by_cases hJ : J = 0
  · subst J
    refine ⟨0, by simp, ?_⟩
    simp
  · have hJmem : J ∈ Finset.Icc J J := by simp
    refine ⟨J, hJmem, ?_⟩
    have h := hbound J hJmem
    by_cases hn : ((S : Set ℕ) ∩ Icc 1 (2 ^ J)).ncard = 0
    · simp [hn]
    · have hnpos : 0 < ((S : Set ℕ) ∩ Icc 1 (2 ^ J)).ncard := Nat.pos_of_ne_zero hn
      have hJpos : 0 < J := Nat.pos_of_ne_zero hJ
      have hpow : 0 < 2 ^ J := pow_pos (by omega) J
      by_contra hnot
      have hnot' : 2 ^ J < d * ((S : Set ℕ) ∩ Icc 1 (2 ^ J)).ncard ^ 2 * J := by omega
      have hle : d * ((S : Set ℕ) ∩ Icc 1 (2 ^ J)).ncard ^ 2 * J ≤
          C * 2 ^ J := by
        calc
          d * ((S : Set ℕ) ∩ Icc 1 (2 ^ J)).ncard ^ 2 * J ≤
              ((S : Set ℕ) ∩ Icc 1 (2 ^ J)).ncard ^ 2 * J := by
            exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left hd)
          _ ≤ C * 2 ^ J := h
      have hC : 0 < C := by
        by_contra hC
        have hC0 : C = 0 := by omega
        simp [hC0] at h
        have hzero : ((S : Set ℕ) ∩ Icc 1 (2 ^ J)).ncard ^ 2 * J = 0 := by omega
        simp [hzero] at hnot'
      have hCpos : 0 < C * 2 ^ J := Nat.mul_pos hC hpow
      omega
