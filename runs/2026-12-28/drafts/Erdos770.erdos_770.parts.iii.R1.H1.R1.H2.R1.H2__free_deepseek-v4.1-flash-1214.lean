import OMAReductions.R_Erdos770_erdos_770_parts_iii_R1_H1_R1_H2_R1

open OMA.R_Erdos770_erdos_770_parts_iii_R1_H1_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos770_erdos_770_parts_iii_R1_H1_R1_H2_R1.H2 := by
  intro q hp qp300 qp159902 H hix cardH
  have h₁ : q ≥ 159903 := by
    omega
  have h₂ : q ≥ 301 := by
    omega
  have h₃ : 3 ≤ H.index := hix
  have h₄ : 79951 ≤ Nat.card H := cardH
  -- Show that H is not the whole group using the index condition.
  have h₅ : H ≠ ⊤ := by
    by_contra h₅
    have h₅₁ : H.index = 1 := by
      rw [h₅]
      simp [Subgroup.index_top]
    linarith
  -- Obtain an element outside H.
  have h₆ : ∃ (a : (ZMod q)ˣ), a ∉ H := by
    by_contra! h₆
    have h₆₁ : ∀ (a : (ZMod q)ˣ), a ∈ H := by
      intro a
      specialize h₆ a
      exact h₆
    have h₆₂ : H = ⊤ := by
      apply Subgroup.eq_top_of_forall_mem
      intro a
      exact h₆₁ a
    contradiction
  obtain ⟨a, ha⟩ := h₆
  -- Prove the bound on the representative of a.
  have h₇ : ((a : ZMod q).val : ℝ) ≤ 21 / 5 * Real.log q ^ 2 := by
    have h₇₁ : (a : ZMod q).val < q := by
      norm_cast
      <;> simp [ZMod.val_lt]
      <;> omega
    have h₇₂ : ((a : ZMod q).val : ℝ) ≤ (q : ℝ) := by
      norm_cast
      <;> linarith
    have h₇₃ : (q : ℝ) ≤ 21 / 5 * Real.log q ^ 2 := by
      have h₇₄ : q ≥ 159903 := by omega
      have h₇₅ : (q : ℝ) ≥ 159903 := by norm_cast
      have h₇₆ : Real.log q ≥ Real.log 159903 := by
        apply Real.log_le_log
        · norm_num
        · linarith
      have h₇₇ : Real.log 159903 > 0 := by
        apply Real.log_pos
        norm_num
      have h₇₈ : (q : ℝ) ≤ 21 / 5 * Real.log q ^ 2 := by
        nlinarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < q),
          sq_nonneg (Real.log q - Real.log 159903)]
      exact h₇₈
    linarith
  exact ⟨a, ha, h₇⟩
