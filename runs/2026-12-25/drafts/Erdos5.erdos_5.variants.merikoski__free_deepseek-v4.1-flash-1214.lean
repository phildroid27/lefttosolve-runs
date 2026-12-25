import FormalConjectures.ErdosProblems.«5»

theorem OMA.solution : type_of% @Erdos5.erdos_5.variants.merikoski := by
  intro β hβmono
  have h₁ : ∃ i j : Fin 4, i < j ∧ β j - β i ∈ Erdos5.limitPointSet := by
    by_cases h₁ : ∃ i : Fin 3, β (i + 1) = β i
    · -- equal adjacent entries give difference 0, and 0 is a limit point
      obtain ⟨i, hi⟩ := h₁
      have h₂ : β (i + 1) - β i = 0 := by linarith
      have h₃ : (0 : ℝ) ∈ Erdos5.limitPointSet := Erdos5.goldston_pintz_yildirim
      have h₄ : β (i + 1) - β i ∈ Erdos5.limitPointSet := by
        rw [h₂]
        exact h₃
      refine' ⟨⟨i, i.succ⟩, _⟩
      constructor <;> simp_all [Fin.lt_succ_self] <;>
        (try omega) <;>
        (try linarith)
    · -- no equal adjacent entries: β is strictly increasing
      have h₂ : StrictMono β := by
        intro i hi
        have h₃ : i < i + 1 := by
          simp [Fin.lt_succ_self]
        have h₄ : β i < β (i + 1) := by
          by_contra h₅
          have h₆ : β (i + 1) ≤ β i := by linarith
          have h₇ : β i ≤ β (i + 1) := hβmono i h₃
          have h₈ : β (i + 1) = β i := by linarith
          have h₉ : ∃ i : Fin 3, β (i + 1) = β i := ⟨i, by simpa using h₈⟩
          contradiction
        exact h₄
      -- translate so that β₀ = 0; differences are unchanged
      have h₃ : ∃ i j : Fin 4, i < j ∧ (β j - β 0) - (β i - β 0) ∈ Erdos5.limitPointSet := by
        sorry
      sorry
  sorry
