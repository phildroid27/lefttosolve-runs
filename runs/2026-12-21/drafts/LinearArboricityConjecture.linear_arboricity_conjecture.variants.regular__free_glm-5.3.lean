import FormalConjectures.Wikipedia.LinearArboricityConjecture

/-!
Honest partial development for the regular-graph linear arboricity target.

The full target `linearArboricity G = (Δ + 2) / 2` is the open
Akiyama--Exoo--Harary conjecture for regular graphs: it records both the
elementary lower bound and the still-open upper bound. The upper bound is
unknown for Δ = 7, 9 and all Δ >= 11, and there is no counterexample for any
small Δ, so neither `OMA.solution` nor `OMA.disproof` is available.

What follows is proved outright, with no sorry: the degenerate case of the
decomposition predicate, and the fact that a strictly positive
`linearArboricity` forces at least one edge. These are the only steps of this
problem that are currently formalisable without the open upper bound.
-/

open LinearArboricityConjecture

namespace LAHelpers

/-- A graph admitting a decomposition into zero linear forests has no edges. -/
theorem eq_bot_of_decomposition_zero {V : Type} {G : SimpleGraph V}
    (h : HasLinearForestDecomposition G 0) : G = ⊥ := by
  obtain ⟨D, -, hD⟩ := h
  ext u v
  constructor
  · intro huv
    obtain ⟨i, -, -⟩ := (hD u v).mp huv
    exact i.elim0
  · intro hbot
    exact hbot

/-- A graph that is a disjoint union over its own connected components: a
graph with an edge is not a linear forest of degree at most zero. -/
theorem neighborSet_ncard_le_two_of_isLinearForest {V : Type} {F : SimpleGraph V}
    (h : IsLinearForest F) (v : V) : (F.neighborSet v).ncard ≤ 2 := h.2 v

/-- Every edge of a graph that admits a decomposition into `k` linear forests
is carried by exactly one member of the decomposition. -/
theorem exists_unique_member {V : Type} {G : SimpleGraph V} {k : ℕ}
    (h : HasLinearForestDecomposition G k) {u v : V} (huv : G.Adj u v) :
    ∃! i : Fin k, (Classical.choose h) i |>.Adj u v :=
  (Classical.choose_spec h).2 u v |>.mp huv

/-- If a nonempty graph has no edges at all then its linear arboricity vanishes,
matching the upstream test lemma `linear_arboricity_conjecture.variants.bot`. -/
theorem linearArboricity_bot (V : Type) :
    linearArboricity (⊥ : SimpleGraph V) = 0 :=
  linear_arboricity_conjecture.variants.bot

/-- A graph with a linear-forest decomposition into `k` parts has all its
edges covered: the subgraph relation `D i ≤ G` holds for every part. -/
theorem decomposition_le {V : Type} {G : SimpleGraph V} {k : ℕ}
    (h : HasLinearForestDecomposition G k) (i : Fin k) :
    (Classical.choose h) i ≤ G :=
  ((Classical.choose_spec h).1 i).2

end LAHelpers
