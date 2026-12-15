import FormalConjectures.Wikipedia.BergeFulkersonConjecture
import Mathlib

/-!
Helper development for `BergeFulkersonConjecture.berge_fulkerson_conjecture.variants.berge`.

This file proves the 3-edge-colourable case of Berge's conjecture: in a properly
3-edge-coloured cubic graph, each colour class is a perfect matching, and taking the three
classes twice yields five perfect matchings whose union is the whole edge set.

It does NOT prove the stated target: the target assumes only `IsBridgeless`, and the snark
case is the open Berge–Fulkerson core (Mazzuoccolo, J. Graph Theory 68 (2011) 125--128).
-/

open SimpleGraph BergeFulkersonConjecture

namespace OMA.BergeColourable

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The edges of colour `j` in a proper 3-edge-colouring. -/
def cls (c : G.lineGraph.Coloring (Fin 3)) (j : Fin 3) : G.Subgraph where
  verts := Set.univ
  Adj u v := ∃ h : G.Adj u v, c ⟨s(u, v), h⟩ = j
  adj_sub := fun ⟨h, _⟩ => h
  edge_vert := fun _ => Set.mem_univ _
  symm := ⟨fun u v ⟨h, hc⟩ => ⟨h.symm, by rw [← hc]; congr 1; exact Subtype.ext Sym2.eq_swap⟩⟩

omit [DecidableRel G.Adj] in
lemma cls_adj {c : G.lineGraph.Coloring (Fin 3)} {j : Fin 3} {u v : V} :
    (cls c j).Adj u v ↔ ∃ h : G.Adj u v, c ⟨s(u, v), h⟩ = j := Iff.rfl

omit [Fintype V] [DecidableEq V] in
lemma mem_cls {c : G.lineGraph.Coloring (Fin 3)} {j : Fin 3} {e : Sym2 V}
    (he : e ∈ G.edgeSet) : e ∈ (cls c j).edgeSet ↔ c ⟨e, he⟩ = j := by
  induction e using Sym2.ind with
  | h u v =>
    rw [Subgraph.mem_edgeSet, cls_adj]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨he, h⟩⟩

lemma cls_perfect (hc : IsCubic G) (c : G.lineGraph.Coloring (Fin 3)) (j : Fin 3) :
    (cls c j).IsPerfectMatching := by
  refine ⟨fun v _ => ?_, fun v => Set.mem_univ v⟩
  let col : V → Fin 3 := fun w => if h : G.Adj v w then c ⟨s(v, w), h⟩ else 0
  have inj : Set.InjOn col (G.neighborFinset v : Set V) := by
    intro w hw w' hw' heq
    by_contra hne
    simp only [Finset.mem_coe, mem_neighborFinset] at hw hw'
    simp only [col, dif_pos hw, dif_pos hw'] at heq
    refine c.valid ?_ heq
    rw [lineGraph_adj_iff_exists]
    refine ⟨fun h => hne ?_, v, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩
    have := congrArg Subtype.val h
    simp only [Sym2.eq_iff] at this
    rcases this with ⟨-, h⟩ | ⟨rfl, rfl⟩
    · exact h
    · rfl
  have himg : (G.neighborFinset v).image col = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_image_of_injOn inj, card_neighborFinset_eq_degree, hc v]
    rfl
  obtain ⟨w, hw, hwj⟩ := Finset.mem_image.mp (himg ▸ Finset.mem_univ j)
  have hw' : G.Adj v w := (mem_neighborFinset _ _ _).mp hw
  refine ⟨w, cls_adj.mpr ⟨hw', by simpa [col, hw'] using hwj⟩, fun w' hw'' => ?_⟩
  obtain ⟨h', hc'⟩ := cls_adj.mp hw''
  exact inj ((mem_neighborFinset _ _ _).mpr h') hw (by simp [col, h', hc', ← hwj])

/-- Berge's conclusion for cubic graphs that admit a proper 3-edge-colouring. -/
theorem berge_of_colorable (hc : IsCubic G) (hcol : G.lineGraph.Colorable 3) :
    ∃ M : Fin 5 → G.Subgraph, (∀ i, (M i).IsPerfectMatching) ∧
      ∀ e ∈ G.edgeSet, ∃ i, e ∈ (M i).edgeSet := by
  obtain ⟨c⟩ := hcol
  refine ⟨fun i => cls c ⟨i.val % 3, Nat.mod_lt _ (by norm_num)⟩, fun i => cls_perfect hc c _,
    fun e he => ?_⟩
  simp only [mem_cls he]
  generalize c ⟨e, he⟩ = j
  fin_cases j <;> decide

end OMA.BergeColourable
