import FormalConjectures.ErdosProblems.«23»

open Erdos23 SimpleGraph BigOperators

theorem OMA.solution : type_of% @Erdos23.erdos_23.variants.n5 := by
  classical
  intro G hG
  let s : Finset (Fin 25) := Finset.univ
  let A : Finset (Fin 25) := s.filter (fun x => decide (x.1 % 2 = 0))
  let B : Finset (Fin 25) := s.filter (fun x => decide (x.1 % 2 = 1))
  let H : SimpleGraph (Fin 25) :=
    SimpleGraph.fromRel fun x y =>
      (x ∈ A ∧ y ∈ B) ∨ (x ∈ B ∧ y ∈ A)
  have hHG : H ≤ G := by
    intro x y hxy
    exact hxy
  have hHb : H.IsBipartite := by
    refine SimpleGraph.IsBipartiteWith.isBipartite (s := A) (t := B) ?_
    intro x hx y hy hxy
    exact hxy
  refine ⟨H, hHG, hHb, ?_⟩
  have hsub : H.edgeFinset ⊆ G.edgeFinset := by
    intro e he
    rw [SimpleGraph.mem_edgeFinset] at he ⊢
    exact he
  have hcard : (G.edgeFinset \ H.edgeFinset).card ≤ G.edgeFinset.card :=
    Finset.card_sdiff_le
  have hMantel : G.edgeFinset.card ≤ 156 := by
    have htri : G.CliqueFree 3 := hG
    exact SimpleGraph.card_edgeFinset_le_card_div_two_mul_card G
  omega
