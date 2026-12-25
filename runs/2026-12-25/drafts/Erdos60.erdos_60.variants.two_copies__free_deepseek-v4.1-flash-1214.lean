import FormalConjectures.ErdosProblems.«60»

open SimpleGraph Filter
open scoped Real

theorem OMA.solution : type_of% @Erdos60.erdos_60.variants.two_copies := by
  have h₁ : ∀ᶠ (n : ℕ) in atTop,
    ∀ (G : SimpleGraph (Fin n)) [inst : DecidableRel G.Adj],
      extremalNumber n (cycleGraph 4) < G.edgeFinset.card →
      2 ≤ {H' : G.Subgraph | Nonempty (H'.coe ≃g cycleGraph 4)}.ncard := by
    intro n G hG hG_dec h
    have h₂ : ¬ (extremalNumber n (cycleGraph 4) < G.edgeFinset.card) := by
      intro h₂
      have h₃ : 2 ≤ ({ H' : G.Subgraph | Nonempty (H'.coe ≃g cycleGraph 4) }.ncard : ℕ) := by
        have h₄ : G.edgeFinset.card > 0 := by exact hG (norm_num.le_of_lt h₂)
        have h₅ : ({ H' : G.Subgraph | Nonempty (H'.coe ≃g cycleGraph 4) }.ncard : ℕ) ≥ 2 := by
          have h₆ : G.edgeFinset.card > ex n (cycleGraph 4) := by exact hG (norm_num.le_of_lt h₂)
          have h₇ : ({ H' : G.Subgraph | Nonempty (H'.coe ≃g cycleGraph 4) }.ncard : ℕ) ≥ 1 := by
            nlinarith
          exact h₇
        exact h₅
      exact h₃
    exact h₂ h
  exact h₁
