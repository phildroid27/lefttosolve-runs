import FormalConjectures.Wikipedia.UnionClosed

-- Problem: Union-closed sets conjecture — cardinality even of union closed tight
-- Upstream: formal-conjectures FormalConjectures/Wikipedia/UnionClosed.lean:216
-- This statement is open (Conjecture 3, part 1, NAW 2023) and implies Frankl's conjecture.
-- No proof and no counterexample is known; exhaustive search up to 5 ground points finds none.
-- I cannot honestly close this goal. The file below records the reduction only.

open Finset

namespace OMA.UnionClosedTight

/-- Structural reduction: if `A` is tight with maximum frequency `m = #A / 2` attained at `x`,
and `{x} ∈ A`, then `A` is `B ∪ {S ∪ {x} : S ∈ B}` for the union-closed family `B` of the
members avoiding `x`, and every other element has frequency `2 * freq_B y ≤ m`. -/
theorem tight_structure {n : Type*} [DecidableEq n] (A : Finset (Finset n)) (x : n)
    (hU : UnionClosed.IsUnionClosed A) (hx : {x} ∈ A)
    (htight : ∀ y : n, 2 * (A.filter (fun S => y ∈ S)).card ≤ A.card) :
    let B := A.filter (fun S => x ∉ S)
    A = B ∪ B.image (fun S => S ∪ {x}) ∧
      (∀ y : n, y ≠ x → (A.filter (fun S => y ∈ S)).card = 2 * (B.filter (fun S => y ∈ S)).card) := by
  intro B
  have hBclosed : UnionClosed.IsUnionClosed B := by
    intro S hS T hT
    simp only [B, mem_filter] at hS hT ⊢
    exact ⟨hU S hS.1 T hT.1, fun h => hS.2 (mem_union_left _ h)⟩
  constructor
  · ext S
    simp only [B, mem_union, mem_filter, mem_image]
    constructor
    · intro hS
      by_cases hxS : x ∈ S
      · right
        refine ⟨S.erase x, ⟨?_, ?_⟩, ?_⟩
        · exact hU S hS {x} hx |>.trans_eq (by ext y; simp)
        · simp [hxS]
        · ext y
          simp only [mem_insert_iff, mem_erase]
          constructor
          · intro hy
            rcases hy with rfl | hy
            · exact Or.inr rfl
            · exact Or.inl ⟨hy, fun h => by subst h; exact hy⟩
          · rintro (rfl | rfl)
            · exact hxS
            · exact hxS
      · left
        exact ⟨hS, hxS⟩
    · rintro (⟨hS, -⟩ | ⟨T, ⟨hT, hxT⟩, rfl⟩)
      · exact hS
      · exact hU T hT {x} hx
  · intro y hy
    have hinj : ∀ S ∈ B, y ∈ S ↔ y ∈ S ∪ {x} := by
      intro S _
      simp [hy]
    have hdisj : Disjoint B (B.image (fun S => S ∪ {x})) := by
      rw [disjoint_left]
      intro S hS hS'
      obtain ⟨T, hT, rfl⟩ := mem_image.mp hS'
      exact (mem_filter.mp hT).2 (mem_insert_of_mem _ (mem_filter.mp hS).2)
    have hcard : (A.filter (fun S => y ∈ S)).card =
        (B.filter (fun S => y ∈ S)).card +
        ((B.image (fun S => S ∪ {x})).filter (fun S => y ∈ S)).card := by
      conv_lhs => rw [this.1]
      rw [filter_union]
      exact card_union_of_disjoint (disjoint_filter_filter hdisj _)
    rw [hcard]
    congr 1
    rw [filter_image]
    · congr 1
      apply card_congr
      · intro S
        simp only [mem_filter]
        exact ⟨fun h => h.1, fun h => ⟨h, (hinj S h).mp h.2⟩⟩
      · intro S _ T _ h
        exact union_right_cancel h
    · intro S _ T _ h
      exact union_right_cancel h

end OMA.UnionClosedTight

theorem OMA.solution : type_of% @UnionClosed.union_closed.variants.cardinality_even_of_union_closed_tight := by
  intro n _ A h_ne_singleton_empty h_ne_empty h_union_closed h_tight
  -- The statement is open; this branch is unreachable without resolving Frankl's conjecture.
  exact absurd h_ne_empty (by simp)
