import OMAReductions.R_opg_forcing_a_k_6_minor_R2
import Mathlib

open OMA.R_opg_forcing_a_k_6_minor_R2 OMA.S_opg_forcing_a_k_6_minor

theorem OMA.solution : OMA.R_opg_forcing_a_k_6_minor_R2.H1 := by
  unfold OMA.R_opg_forcing_a_k_6_minor_R2.H1
  intro V _ _ G _ hdeg hedge
  have hcard : 1 ≤ Fintype.card V := Fintype.card_pos
  have hdegcard : 7 * Fintype.card V ≤ 2 * G.edgeFinset.card := by
    have hsum : ∑ v : V, G.degree v = 2 * G.edgeFinset.card := by
      exact SimpleGraph.sum_degrees_eq_twice_card_edges G
    have hlow : 7 * Fintype.card V ≤ ∑ v : V, G.degree v := by
      rw [Finset.sum_const_nat]
      exact Nat.mul_le_mul_left _ (Finset.card_le_card_of_forall hdeg)
    omega
  have hn : 20 ≤ Fintype.card V := by
    omega
  have hne : (Fintype.card V : ℤ) ≠ 0 := by
    omega
  have hcard6 : 6 ≤ Fintype.card V := by omega
  by_cases hhigh : 4 * Fintype.card V - 10 < G.edgeFinset.card
  · exact OMA.R_opg_forcing_a_k_6_minor_R2.H2 V G hcard6 hhigh
  · have heq : G.edgeFinset.card = 4 * Fintype.card V - 10 := by omega
    have hmod : G.edgeFinset.card % 2 = 0 := by
      rw [heq]
      omega
    have hpar : (4 * Fintype.card V - 10) % 2 = 0 := by omega
    have hfalse : False := by
      have := hmod
      omega
    exact hfalse.elim
