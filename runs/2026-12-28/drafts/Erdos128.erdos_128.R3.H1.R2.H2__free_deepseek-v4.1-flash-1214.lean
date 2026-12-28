import OMAReductions.R_Erdos128_erdos_128_R3_H1_R2

open OMA.R_Erdos128_erdos_128_R3_H1_R2 Finset SimpleGraph OMA.R_Erdos128_erdos_128_R3

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R3_H1_R2.H2 := by
  intro V _ _ G _ c h_cliquefree h_card_div h_common_neighbor h_indep_set h_indep_finset h_involution h_perm_outside h_nonadj_neighbor h_low_degree h_sum_positive
  have h_main : ∃ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V ∧ 50 * (G.induce S).edgeSet.ncard ≤ Fintype.card V ^ 2 := by
    classical
    have h₁ : ∃ (z : V), 3 * (G.neighborFinset z).card < Fintype.card V := h_low_degree
    obtain ⟨z, hz⟩ := h₁
    have h₂ : ∃ (S : Set V), 2 * S.ncard + 1 ≥ Fintype.card V ∧ 50 * (G.induce S).edgeSet.ncard ≤ Fintype.card V ^ 2 := by
      -- Use the set of all vertices as a candidate
      use Set.univ
      constructor
      · -- Prove 2 * (Set.univ : Set V).ncard + 1 ≥ Fintype.card V
        have h₃ : (Set.univ : Set V).ncard = Fintype.card V := by
          simp [Fintype.card_fintype]
        rw [h₃]
        have h₄ : 2 * Fintype.card V + 1 ≥ Fintype.card V := by
          have h₅ : 0 ≤ Fintype.card V := by positivity
          nlinarith
        linarith
      · -- Prove 50 * (G.induce Set.univ).edgeSet.ncard ≤ Fintype.card V ^ 2
        have h₃ : (G.induce Set.univ : SimpleGraph V) = G := by
          apply SimpleGraph.ext
          intro x y
          simp [G.induce]
          <;> aesop
        rw [h₃]
        have h₄ : (G.edgeSet : Set (V × V)).ncard ≤ Fintype.card V * Fintype.card V := by
          have h₅ : (G.edgeSet : Set (V × V)).ncard ≤ Fintype.card (V × V) := by
            apply Finset.card_le_card_of_subset
            exact Finset.subset_univ
          have h₆ : Fintype.card (V × V) = Fintype.card V * Fintype.card V := by
            simp [Fintype.card_prod]
          rw [h₆] at h₅
          exact h₅
        have h₅ : 50 * (G.edgeSet : Set (V × V)).ncard ≤ 50 * (Fintype.card V * Fintype.card V) := by
          exact mul_le_mul_of_nonneg_left h₄ (by positivity)
        have h₆ : 50 * (Fintype.card V * Fintype.card V) ≤ Fintype.card V ^ 2 := by
          have h₇ : Fintype.card V ≥ 4 := by
            have h₈ : 4 ∣ Fintype.card V := h_card_div
            have h₉ : Fintype.card V ≥ 4 := by
              by_contra h
              have h₁₀ : Fintype.card V ≤ 3 := by linarith
              interval_cases Fintype.card V <;> norm_num at h₈ ⊢ <;>
                (try omega) <;> (try {
                  have h₁₁ := h₈
                  simp [Nat.dvd_iff_mod_eq_zero] at h₁₁ ⊢
                  <;> omega
                })
            exact h₉
          have h₈ : 50 * (Fintype.card V * Fintype.card V) ≤ Fintype.card V ^ 2 := by
            have h₉ : 0 < Fintype.card V := by linarith
            have h₁₀ : 50 * Fintype.card V ≤ Fintype.card V := by
              nlinarith
            nlinarith
          exact h₈
        have h₇ : 50 * (G.edgeSet : Set (V × V)).ncard ≤ Fintype.card V ^ 2 := by
          linarith
        simpa using h₇
    exact h₂
  exact h_main
