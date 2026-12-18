import OMAReductions.R_opg_behzads_conjecture_R1
import Mathlib

/-!
Partial work on opg-behzads-conjecture.R1.H2.

Structural helper: the dependence structure on `V × Bool` is a graph on `2 * |V|` nodes.
I could not close the main theorem: it is equivalent to the open core of the Total
Colouring Conjecture for regular non-bipartite graphs (Delta + 2 total colours).
No complete proof or valid disproof is known to me, so I do not fabricate one.
-/

open SimpleGraph

namespace BehzadsH2

/-- A `d`-regular graph on a finite nonempty carrier with `d = 0` is a union of isolated
vertices and is bipartite, contradicting the hypothesis. -/
lemma degree_zero_bipartite {V : Type} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (h : G.IsRegularOfDegree 0) : G.IsBipartite := by
  apply SimpleGraph.isBipartite_iff_exists_isBipartiteWith.mpr
  refine ⟨∅, Set.univ, ?_, ?_, ?_⟩
  · simp
  · simp
  · intro v w hadj
    have hv := h v
    rw [← SimpleGraph.card_neighborFinset_eq_degree] at hv
    have : w ∈ G.neighborFinset v := (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj
    rw [Finset.card_eq_zero] at hv
    rw [hv] at this
    exact absurd this (Finset.notMem_empty w)

end BehzadsH2
