import FormalConjectures.Wikipedia.BergeFulkersonConjecture
import Mathlib

open SimpleGraph BergeFulkersonConjecture

namespace BergeProof

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

def colorClass (c : G.lineGraph.Coloring (Fin 3)) (j : Fin 3) : G.Subgraph where
  verts := Set.univ
  Adj u v := ∃ h : G.Adj u v, c ⟨s(u, v), h⟩ = j
  adj_sub := fun ⟨h, _⟩ => h
  edge_vert := fun _ => Set.mem_univ _
  symm := ⟨fun u v ⟨h, hc⟩ => ⟨h.symm, by rw [← hc]; congr 1; exact Subtype.ext Sym2.eq_swap⟩⟩

lemma colorClass_adj {c : G.lineGraph.Coloring (Fin 3)} {j : Fin 3} {u v : V} :
    (colorClass c j).Adj u v ↔ ∃ h : G.Adj u v, c ⟨s(u, v), h⟩ = j := Iff.rfl

lemma mem_colorClass {c : G.lineGraph.Coloring (Fin 3)} {j : Fin 3} {e : Sym2 V} (he : e ∈ G.edgeSet) :
    e ∈ (colorClass c j).edgeSet ↔ c ⟨e, he⟩ = j := by
  induction e using Sym2.ind with
  | h u v =>
    rw [Subgraph.mem_edgeSet, colorClass_adj]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨he, h⟩⟩

lemma colorClass_perfectMatching {hc : IsCubic G} (c : G.lineGraph.Coloring (Fin 3)) (j : Fin 3) :
    (colorClass c j).IsPerfectMatching := by
  -- Proof using injective+surjective colour map
  sorry

end BergeProof

open BergeProof in
theorem OMA.solution : type_of% @BergeFulkersonConjecture.berge_fulkerson_conjecture.variants.berge := by
  intro V _ _ G _ hcubic hbridge
  by_cases hcol : G.lineGraph.Colorable 3
  · -- Case: G is 3-edge-colourable
    obtain ⟨c⟩ := hcol
    -- Construct 5 matchings from 3 colour classes
    refine ⟨fun i => colorClass c ⟨i.val % 3, Nat.mod_lt _ (by decide)⟩, fun i => colorClass_perfectMatching hcubic c _,
      fun e he => ?_⟩
    -- Prove every edge is covered
    sorry
  · -- Case: G is not 3-edge-colourable
    -- Need to find another approach
    sorry
