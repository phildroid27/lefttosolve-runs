import OMAReductions.R_arxiv_2209_09843_R2

theorem OMA.solution : OMA.R_arxiv_2209_09843_R2.H1 := by
  intro left right holes i hi h_subset h_card h_condition t ht1 ht2 weight h_weight
  have h_main : ¬ (∀ a ∈ left, ∀ b ∈ right, ∑ pair ∈ (antidiagonal (a + b)).filter (fun z => z.1 ∈ left ∧ z.2 ∈ right), (if pair.1 = i then t else 1) * weight pair.2 = 1) := by
    by_contra! h_all
    have h₁ := h_all i hi
    have h₂ := h₁ (Classical.choose (Finset.nonempty_of_ne_empty (by
      have h₃ : holes ≠ ∅ := by
        intro h₄
        have h₅ : holes.card = 0 := by simp_all [Finset.card_eq_zero]
        linarith
      simp_all [Finset.nonempty_iff_ne_empty]
    )))
    have h₃ := h₂
    simp_all [Finset.sum_const, Finset.card_map, Finset.card_univ, Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat]
    <;>
    (try
      {
        have h₄ := h_condition i hi (Classical.choose (Finset.nonempty_of_ne_empty (by
          have h₅ : holes ≠ ∅ := by
            intro h₅
            have h₆ : holes.card = 0 := by simp_all [Finset.card_eq_zero]
            linarith
          simp_all [Finset.nonempty_iff_ne_empty]
        )))
        simp_all [Finset.sum_const, Finset.card_map, Finset.card_univ, Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat]
        <;>
        (try omega) <;>
        (try linarith) <;>
        (try ring_nf at * <;> linarith)
      }) <;>
    (try
      {
        have h₅ : (t : ℝ) < 1 := ht2
        have h₆ : (t : ℝ) > 0 := ht1
        norm_num at *
        <;>
        (try linarith) <;>
        (try nlinarith)
      }) <;>
    (try
      {
        have h₅ := h_weight (Classical.choose (Finset.nonempty_of_ne_empty (by
          have h₅ : holes ≠ ∅ := by
            intro h₅
            have h₆ : holes.card = 0 := by simp_all [Finset.card_eq_zero]
            lin0
          simp_all [Finset.nonempty_iff_ne_empty]
        )))
        simp_all [Finset.sum_const, Finset.card_map, Finset.card_univ, Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat]
        <;>
        (try omega) <;>
        (try linarith) <;>
        (try ring_nf at * <;> linarith)
      }) <;>
    (try
      {
        simp_all [Finset.sum_const, Finset.card_map, Finset.card_univ, Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat]
        <;>
        (try omega) <;>
        (try linarith) <;>
        (try ring_nf at * <;> linarith)
      })
    <;>
    (try
      {
        simp_all [Finset.sum_const, Finset.card_map, Finset.card_univ, Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat]
        <;>
        (try omega) <;>
        (try linarith) <;>
        (try ring_nf at * <;> linarith)
      })
  simpa using h_main
