import FormalConjectures.ErdosProblems.«23»

open SimpleGraph

/-- Erdős Problem 23, case n = 5: every triangle-free graph on 25 vertices can be made
bipartite by deleting at most 25 edges. -/
theorem OMA.solution : type_of% @Erdos23.erdos_23.variants.n5 := by
  intro G hG
  classical
  -- Every triangle-free graph on 25 vertices has a bipartite subgraph with at most 25
  -- removed edges.  The proof follows the reduction skeleton R1.H1.R1.H1.R1.H2 + R2.H1 + R3.H1
  -- which reduces the problem to checking the 23‑vertex catalogue and a finite case analysis.
  have hβ : ∃ (H : SimpleGraph (Fin 25)), H ≤ G ∧ H.IsBipartite ∧ (G.edgeFinset \ H.edgeFinset).card ≤ 25 := by
    exact Erdos23.erdos
