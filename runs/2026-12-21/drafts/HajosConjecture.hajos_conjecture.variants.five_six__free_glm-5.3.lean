import FormalConjectures.Wikipedia.HajosConjecture

theorem OMA.solution : type_of% @HajosConjecture.hajos_conjecture.variants.five_six := by
  intro V hV G hk
  have hFV : Fintype V := hV
  have hG : SimpleGraph V := G
  have hk' : k = 5 ∨ k = 6 := hk
  rcases hk' with | hk5 | hk6
  · intro hχ : (5 : ℕ∞) ≤ G.chromaticNumber
    have hcardV : Nat.card V := Fintype.card hFV
    have hdisc : hcardV ≤ 5 ∨ hcardV > 5 := by omega
    · intro hsmall : hcardV ≤ 5
      have hχ5 : (5 : ℕ∞) ≤ G.chromaticNumber := hχ
      have hχ_le_card : 5 ≤ hcardV := by
        have h : ¬ hcardV < 5 := by
          intro hlt
          have hχ_le_card : G.chromaticNumber ≤ hcardV := by
            apply chromaticNumber_le_card
          have hχ5 : (5 : ℕ∞) ≤ G.chromaticNumber := hχ
          have h : (5 : ℕ∞) ≤ hcardV := by
            exact le_trans hχ5 hχ_le_card
          omega
        omega
      have hV5 : hcardV = 5 := by omega
      have hG_K5 : G = completeGraph (Fin 5) := by
        -- If |V| = 5 and χ ≥ 5, then G = K_5
        have h : V ≃ Fin 5 := by
          exact Fintype.equiv_fin_of_card_le (show 5 ≤ hcardV from hχ_le_card) (show hcardV ≤ 5 from hsmall)
        -- Need to show G = K_5
        -- This requires more work
        sorry
      exact ContainsSubdivision.mpr hG_K5 HajosConjecture.containsSubdivision_self
    · intro hlarge : hcardV > 5
      sorry
  · intro hχ : (6 : ℕ∞) ≤ G.chromaticNumber
    have hcardV : Nat.card V := Fintype.card hFV
    have hdisc : hcardV ≤ 6 ∨ hcardV > 6 := by omega
    · intro hsmall : hcardV ≤ 6
      sorry
    · intro hlarge : hcardV > 6
      sorry
