import FormalConjectures.ErdosProblems.«617``
import Mathlib
import Mathlib.Tactic

/-- Erdős Problem 617: every r-colouring of K_{r²+1} has an (r+1)-set missing a colour. -/

theorem OMA.solution : type_of% @Erdos617.erdos_617 := by
  intro r hr V hV coloring
  have h₁ : ∃ (S : Finset V) (k : Fin r), S.card = r + 1 ∧ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → coloring s(u, v) ≠ k := by
    sorry
  exact h₁
