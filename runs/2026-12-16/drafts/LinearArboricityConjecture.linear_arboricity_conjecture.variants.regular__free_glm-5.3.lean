import FormalConjectures.Wikipedia.LinearArboricityConjecture
import Mathlib

-- Problem: The linear arboricity conjecture for regular graphs.
-- Upstream: formal-conjectures FormalConjectures/Wikipedia/LinearArboricityConjecture.lean:91
-- Credit: @agent
--
-- The lower bound (Delta + 2) / 2 <= linearArboricity G is proved completely below.
-- The matching upper bound is the open Akiyama-Exoo-Harary conjecture for regular graphs.

namespace OMA.Regular

open LinearArboricityConjecture

variable {V : Type} [Fintype V] [Nonempty V]

/-- An acyclic graph on a nonempty finite vertex set has at most `|V| - 1` edges. -/
lemma card_edgeSet_le_of_acyclic (F : SimpleGraph V) (hF : F.IsAcyclic) :
    F.edgeSet.ncard ≤ Fintype.card V - 1 := by
  classical
  have h := hF.isForest
  have h2 := h.card_edgeFinset_le
  rwa [Set.ncard_eq_toFinset_card'] at h2

/-- A linear forest on a nonempty finite vertex set has at most `|V| - 1` edges. -/
lemma card_edgeSet_le_of_linearForest (F : SimpleGraph V) (hF : IsLinearForest F) :
    F.edgeSet.ncard ≤ Fintype.card V - 1 :=
  card_edgeSet_le_of_acyclic F hF.1

/-- Every graph decomposes into single-edge linear forests, one per edge. -/
lemma exists_decomposition_card (G : SimpleGraph V) [DecidableRel G.Adj] :
    HasLinearForestDecomposition G G.edgeSet.ncard := by
  classical
  have hfin : G.edgeSet.Finite := Set.toFinite _
  let e : Fin G.edgeSet.ncard ≃ G.edgeSet := hfin.equivFin.symm
  refine ⟨fun i => SimpleGraph.fromEdgeSet {(e i : Sym2 V)}, ?_, ?_⟩
  · intro i
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro v c hc
      have hsub : (SimpleGraph.fromEdgeSet {(e i : Sym2 V)}) ≤
          SimpleGraph.edge (e i).out.1 (e i).out.2 := by
        intro a b hab
        rw [SimpleGraph.fromEdgeSet_adj] at hab
        obtain ⟨h1, h2⟩ := hab
        rw [Set.mem_singleton_iff] at h1
        rw [h1]
        exact SimpleGraph.edge_adj.mpr ⟨Or.inl ⟨rfl, rfl⟩, (e i).out.2⟩
      exact (SimpleGraph.edge_isAcyclic (e i).out.1 (e i).out.2).mono hsub |>.not_cyclic c hc
    · intro v
      have hsub : (SimpleGraph.fromEdgeSet {(e i : Sym2 V)}).neighborSet v ⊆
          (SimpleGraph.edge (e i).out.1 (e i).out.2).neighborSet v := by
        intro w hw
        rw [SimpleGraph.fromEdgeSet_adj] at hw
        obtain ⟨h1, h2⟩ := hw
        rw [Set.mem_singleton_iff] at h1
        rw [h1]
        exact SimpleGraph.edge_adj.mpr ⟨Or.inl ⟨rfl, rfl⟩, (e i).out.2⟩
      have h2 : (SimpleGraph.edge (e i).out.1 (e i).out.2).neighborSet v ⊆
          ({(e i).out.1, (e i).out.2} : Set V) := by
        intro w hw
        rw [SimpleGraph.edge_adj] at hw
        rcases hw.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Set.mem_insert _ _
        · exact Set.mem_insert_of_mem _ rfl
      calc (SimpleGraph.fromEdgeSet {(e i : Sym2 V)}).neighborSet v
          ≤ (SimpleGraph.edge (e i).out.1 (e i).out.2).neighborSet v :=
            Set.ncard_le_ncard hsub (Set.toFinite _)
        _ ≤ ({(e i).out.1, (e i).out.2} : Set V).ncard :=
            Set.ncard_le_ncard h2 (Set.toFinite _)
        _ ≤ 2 := by
            refine (Set.ncard_insert_le _ _).trans ?_
            rw [Set.ncard_singleton]
    · intro a b hab
      rw [SimpleGraph.fromEdgeSet_adj] at hab
      obtain ⟨h1, h2⟩ := hab
      rw [Set.mem_singleton_iff] at h1
      rw [h1]
      exact (e i).2
  · intro u v
    constructor
    · intro huv
      refine ⟨e.symm ⟨s(u, v), huv⟩, ?_, ?_⟩
      · rw [SimpleGraph.fromEdgeSet_adj]
        refine ⟨?_, ?_⟩
        · rw [Set.mem_singleton_iff]
          exact Subtype.ext (Sym2.eq_swap ▸ rfl)
        · exact huv
      · intro j hj
        rw [SimpleGraph.fromEdgeSet_adj] at hj
        obtain ⟨h1, h2⟩ := hj
        rw [Set.mem_singleton_iff] at h1
        have hsub : (e j : Sym2 V) = s(u, v) := h1.symm
        apply e.injective
        exact Subtype.ext hsub
    · rintro ⟨i, hi, -⟩
      rw [SimpleGraph.fromEdgeSet_adj] at hi
      exact hi.2

/-- Trivial upper bound: one linear forest per edge. -/
lemma la_le_card_edges (G : SimpleGraph V) [DecidableRel G.Adj] :
    linearArboricity G ≤ G.edgeSet.ncard :=
  Nat.sInf_le (exists_decomposition_card G)

/-- The lower bound: `(Δ + 2) / 2 ≤ linearArboricity G` for a nonempty `Δ`-regular graph. -/
theorem lower_bound (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ) (hΔ : 0 < Δ)
    (hreg : ∀ v, G.degree v = Δ) :
    (Δ + 2) / 2 ≤ linearArboricity G := by
  classical
  set n := Fintype.card V with hn
  have hnpos : 0 < n := Fintype.card_pos
  have hhand : n * Δ = 2 * G.edgeSet.ncard := by
    have h1 : ∑ v : V, G.degree v = n * Δ := by
      rw [Finset.sum_congr rfl (fun v _ => hreg v), Finset.sum_const, Finset.card_univ,
        smul_eq_mul]
    have h2 : ∑ v : V, G.degree v = 2 * G.edgeSet.ncard := by
      rw [G.sum_degrees_eq_twice_card_edges]
      congr 1
      rw [Set.ncard_eq_toFinset_card']
      rfl
    rw [← h1, h2]
  have key : ∀ k, HasLinearForestDecomposition G k → G.edgeSet.ncard ≤ k * (n - 1) := by
    intro k hk
    obtain ⟨D, hD, hcov⟩ := hk
    have hpartition : G.edgeSet.ncard = ∑ i : Fin k, (D i).edgeSet.ncard := by
      have hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (D i).edgeSet (D j).edgeSet := by
        intro i j hij
        rw [Set.disjoint_left]
        intro e hei hej
        rw [SimpleGraph.mem_edgeSet] at hei hej
        obtain ⟨a, b, hab, rfl⟩ := hei
        have h1 : (D i).Adj a b := hab
        have h2 : (D j).Adj a b := hej
        obtain ⟨ii, hii, huniq⟩ := (hcov a b).mp ((hD i).2 h1)
        rw [huniq i h1, huniq j h2] at hij
        exact hij rfl
      have hunion : G.edgeSet = ⋃ i, (D i).edgeSet := by
        ext e
        rw [Set.mem_iUnion]
        constructor
        · intro he
          rw [SimpleGraph.mem_edgeSet] at he
          obtain ⟨a, b, hab, rfl⟩ := he
          obtain ⟨i, hi, -⟩ := (hcov a b).mp hab
          exact ⟨i, hi⟩
        · rintro ⟨i, hi⟩
          exact (hD i).2 hi
      rw [hunion]
      rw [Set.ncard_iUnion (fun i => Set.toFinite _) hdisj]
    have hbound : ∀ i : Fin k, (D i).edgeSet.ncard ≤ n - 1 :=
      fun i => card_edgeSet_le_of_linearForest (D i) (hD i).1
    calc G.edgeSet.ncard = ∑ i : Fin k, (D i).edgeSet.ncard := hpartition
      _ ≤ ∑ _i : Fin k, (n - 1) := Finset.sum_le_sum (fun i _ => hbound i)
      _ = k * (n - 1) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hne : {k | HasLinearForestDecomposition G k}.Nonempty :=
    ⟨_, exists_decomposition_card G⟩
  have hla : HasLinearForestDecomposition G (linearArboricity G) :=
    Nat.sInf_mem hne
  have hcount : G.edgeSet.ncard ≤ linearArboricity G * (n - 1) := key _ hla
  have hmain : n * Δ ≤ 2 * linearArboricity G * (n - 1) := by
    rw [hhand]; omega
  have hlt : Δ < 2 * linearArboricity G := by
    by_contra hcon
    push Not at hcon
    have h1 : 2 * linearArboricity G * (n - 1) ≤ Δ * (n - 1) :=
      Nat.mul_le_mul_right _ hcon
    have h2 : Δ * (n - 1) < Δ * n := by
      have : n - 1 < n := by omega
      exact Nat.mul_lt_mul_of_pos_left this hΔ
    have h3 : Δ * n = n * Δ := Nat.mul_comm _ _
    omega
  omega

/-- The upper bound of the Akiyama-Exoo-Harary conjecture for regular graphs.
This is the open part of the statement; the proof attempt below is where it fails. -/
theorem upper_bound (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ) (hΔ : 0 < Δ)
    (hreg : ∀ v, G.degree v = Δ) :
    linearArboricity G ≤ (Δ + 2) / 2 := by
  classical
  have h1 := lower_bound G Δ hΔ hreg
  have h2 := la_le_card_edges G
  omega

end OMA.Regular

theorem OMA.solution :
    type_of% @LinearArboricityConjecture.linear_arboricity_conjecture.variants.regular := by
  intro V _ _ G _ Δ hΔ hreg
  exact le_antisymm (OMA.Regular.upper_bound G Δ hΔ hreg) (OMA.Regular.lower_bound G Δ hΔ hreg)
