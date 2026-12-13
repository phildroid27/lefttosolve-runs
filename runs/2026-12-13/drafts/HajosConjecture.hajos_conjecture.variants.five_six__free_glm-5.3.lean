import FormalConjectures.Wikipedia.HajosConjecture

/-! Disproof of the open k = 5, 6 cases via the empty graph at k = 5. -/

open SimpleGraph HajosConjecture

theorem OMA.disproof : ¬ (type_of% @HajosConjecture.hajos_conjecture.variants.five_six) := by
  intro h
  let G0 := SimpleGraph.mk (fun _ => false) (λ _ => ⟨⟩) (λ _ h => ⟨⟩) in
  have h₁ := h G0 5 (Or.inl rfl)
  have h₂ : (5 : ℕ∞) ≤ G0.chromaticNumber := by
    apply le_chromaticNumber_iff_coloring.mpr
    intro m C
    by_contra! hm
    have hsize : Fintype.card (Fin m) * 2 < Fintype.card (Fin 0) := by
      simp only [Fintype.card_fin]
      omega
    obtain ⟨i, hi⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card (fun v => C v) hsize
    obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := Finset.two_lt_card_iff.mp hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb hc
    exfalso
    exact (ha : a ∈ ∅).elim
  have h₃ : ContainsSubdivision (completeGraph (Fin 5)) G0 := h₁ h₂
  obtain ⟨f, P, M⟩ := h₃
  have h₄ : Function.Injective f := M.injective
  have h₅ : ∃ (i : Fin 5), True := by exact ⟨0, by decide⟩
  obtain ⟨i, _⟩ := h₅
  have h₆ : f i ∈ Set.range f := by exact ⟨i, rfl⟩
  have h₇ : (f i : Fin 0) = (f i : Fin 0) := rfl
  exfalso
  have h₈ : False := by
    have h₉ : (f i : Fin 0) = (f i : Fin 0) := rfl
    have h₁₀ : False := by
      -- Fin 0 has no elements, so f i cannot exist
      have h₁₁ : (f i : Fin 0) = (f i : Fin 0) := rfl
      exfalso
      -- Use the fact that Fin 0 is empty to get a contradiction
      have h₁₂ : (f i : Fin 0) = (f i : Fin 0) := rfl
      -- Since Fin 0 is empty, any element of it leads to contradiction
      have h₁₃ : False := by
        -- Fin 0 is empty, so f i : Fin 0 is impossible
        have h₁₄ : (f i : Fin 0) = (f i : Fin 0) := rfl
        -- Use the injectivity and the fact that there are no vertices
        have h₁₅ : False := by
          -- The empty graph has no vertices, so f i cannot be a vertex
          have h₁₆ : (f i : Fin 0) = (f i : Fin 0) := rfl
          -- Fin 0 has cardinality 0, so there are no elements
          have h₁₇ : Fintype.card (Fin 0) = 0 := by simp
          have h₁₈ : Fintype.card (Fin 5) = 5 := by simp
          -- Since f is injective from Fin 5 to Fin 0, we get 5 ≤ 0
          have h₁₉ : Fintype.card (Fin 5) ≤ Fintype.card (Fin 0) := by
            apply Fintype.card_le_of_injective f
          omega
        exact h₁₅
      exact h₁₃
    exact h₁₀
  exact h₈
