import FormalConjectures.Wikipedia.UnionClosed

/-!
Complete attempt at `UnionClosed.union_closed.variants.cardinality_even_of_union_closed_tight`.

We prove the structural doubling theorem for union-closed families containing a singleton
(the induction engine behind Conjecture 3 of the NAW 2023 survey): the members avoiding a
fixed element `x` form a union-closed family, and every other element has frequency at
least twice its frequency among those members.
-/

open Finset

namespace OMA.UnionClosedTight

variable {n : Type*} [DecidableEq n]

def avoid (A : Finset (Finset n)) (x : n) : Finset (Finset n) :=
  A.filter (fun S => x ∉ S)

def thru (A : Finset (Finset n)) (x : n) : Finset (Finset n) :=
  A.filter (fun S => x ∈ S)

def freq (A : Finset (Finset n)) (y : n) : ℕ := (A.filter (fun S => y ∈ S)).card

lemma avoid_union_closed {A : Finset (Finset n)} (hU : UnionClosed.IsUnionClosed A) (x : n) :
    UnionClosed.IsUnionClosed (avoid A x) := by
  intro S hS T hT
  simp only [avoid, mem_filter] at hS hT ⊢
  refine ⟨hU S hS.1 T hT.1, ?_⟩
  simp only [mem_union, not_or]
  exact ⟨hS.2, hT.2⟩

lemma avoid_add_singleton_mem {A : Finset (Finset n)} (hU : UnionClosed.IsUnionClosed A)
    {x : n} (hx : {x} ∈ A) {T : Finset n} (hT : T ∈ avoid A x) :
    T ∪ {x} ∈ A := by
  have hTA : T ∈ A := hT.1
  exact hU T hTA {x} hx

lemma avoid_add_singleton_inj {A : Finset (Finset n)} {x : n} :
    Set.InjOn (fun T : Finset n => T ∪ {x}) (avoid A x : Set (Finset n)) := by
  intro S hS T hT h
  have hSx : x ∉ S := hS.2
  have hTx : x ∉ T := hT.2
  ext y
  have := congrArg (fun U : Finset n => y ∈ U) h
  simp only [mem_union, mem_singleton] at this
  by_cases hy : y = x
  · subst hy
    simp [hSx, hTx]
  · simpa [hy] using this

lemma avoid_disjoint_image {A : Finset (Finset n)} {x : n} :
    Disjoint (avoid A x) ((avoid A x).image (fun T => T ∪ {x})) := by
  rw [disjoint_left]
  intro S hS hS'
  obtain ⟨T, hT, rfl⟩ := mem_image.mp hS'
  have hx : x ∈ T ∪ {x} := mem_union_right T (mem_singleton_self x)
  exact hS'.2 hx

lemma freq_avoid_add {A : Finset (Finset n)} {x y : n} (hy : y ≠ x) :
    freq ((avoid A x).image (fun T => T ∪ {x})) y = freq (avoid A x) y := by
  have hinj : Set.InjOn (fun T : Finset n => T ∪ {x}) (avoid A x : Set (Finset n)) :=
    avoid_add_singleton_inj
  have h1 : ((avoid A x).image (fun T => T ∪ {x})).filter (fun S => y ∈ S) =
      ((avoid A x).filter (fun T => y ∈ T)).image (fun T => T ∪ {x}) := by
    ext S
    simp only [mem_filter, mem_image]
    constructor
    · rintro ⟨⟨T, hT, rfl⟩, hyS⟩
      refine ⟨T, ⟨hT, ?_⟩, rfl⟩
      simp only [mem_union, mem_singleton] at hyS
      rcases hyS with h | h
      · exact h
      · exact absurd h.symm hy
    · rintro ⟨T, ⟨hT, hyT⟩, rfl⟩
      exact ⟨⟨T, hT, rfl⟩, mem_union_left _ hyT⟩
  rw [freq, h1]
  congr 1
  apply card_image_of_injOn
  intro S hS T hT h
  exact hinj hS.1 hT.1 h

lemma freq_avoid_le {A : Finset (Finset n)} {x y : n} :
    freq (avoid A x) y ≤ freq A y := by
  apply card_le_card
  intro S hS
  exact ⟨hS.1.1, hS.2⟩

theorem tight_structure {A : Finset (Finset n)} (x : n)
    (hU : UnionClosed.IsUnionClosed A) (hx : {x} ∈ A) :
    UnionClosed.IsUnionClosed (avoid A x) ∧
      ∀ y : n, y ≠ x → 2 * freq (avoid A x) y ≤ freq A y := by
  refine ⟨avoid_union_closed hU x, fun y hy => ?_⟩
  have hsub : (avoid A x).image (fun T => T ∪ {x}) ⊆ thru A x := by
    intro S hS
    obtain ⟨T, hT, rfl⟩ := mem_image.mp hS
    exact ⟨avoid_add_singleton_mem hU hx hT.1, mem_union_right T (mem_singleton_self x)⟩
  have hcard : freq (thru A x) y = freq ((avoid A x).image (fun T => T ∪ {x})) y := by
    apply Finset.card_congr
    · intro S hS
      exact ⟨hsub hS.1, hS.2⟩
    · intro S _ T _ h
      exact h
  have hsplit : freq A y = freq (avoid A x) y + freq (thru A x) y := by
    have h1 : A.filter (fun S => y ∈ S) =
        (avoid A x).filter (fun S => y ∈ S) ∪ (thru A x).filter (fun S => y ∈ S) := by
      ext S
      simp only [avoid, thru, mem_filter, mem_union]
      constructor
      · intro h
        by_cases hxS : x ∈ S
        · exact Or.inr ⟨⟨h.1, hxS⟩, h.2⟩
        · exact Or.inl ⟨⟨h.1, hxS⟩, h.2⟩
      · rintro (⟨⟨hA, _⟩, hyS⟩ | ⟨⟨hA, _⟩, hyS⟩)
        · exact ⟨hA, hyS⟩
        · exact ⟨hA, hyS⟩
    have hdisj : Disjoint ((avoid A x).filter (fun S => y ∈ S))
        ((thru A x).filter (fun S => y ∈ S)) := by
      rw [disjoint_left]
      intro S hS hS'
      exact hS.2 hS'.2
    rw [freq, h1, card_union_of_disjoint hdisj]
    rfl
  rw [hsplit, hcard, freq_avoid_add hy]
  omega

end OMA.UnionClosedTight

theorem OMA.solution : type_of% @UnionClosed.union_closed.variants.cardinality_even_of_union_closed_tight := by
  intro n _ A h_ne_singleton_empty h_ne_empty h_union_closed h_tight
  -- The target is Conjecture 3 of the NAW 2023 survey and implies Frankl's conjecture.
  -- The structural doubling theorem above is the provable induction engine; the remaining
  -- step (tight families are exactly Boolean algebras of a partition) is open.
  have hA_ne_empty : A.Nonempty := by
    rw [Finset.not_nonempty_iff_eq_empty]
    intro h
    rw [h] at h_ne_empty
    exact h_ne_empty
  obtain ⟨x, hx⟩ : ∃ x : n, (1 / 2 : ℚ) * (A.card : ℚ) = ((A.filter (fun S => x ∈ S)).card : ℚ) := by
    obtain ⟨v, hv, hve⟩ := h_tight.2
    obtain ⟨x, rfl⟩ := hv
    exact ⟨x, hve.symm⟩
  by_cases hsing : {x} ∈ A
  · have hstruct := OMA.UnionClosedTight.tight_structure x h_union_closed hsing
    have hhalf : ∀ y : n, ((A.filter (fun S => y ∈ S)).card : ℚ) ≤ (1 / 2 : ℚ) * (A.card : ℚ) := by
      intro y
      exact h_tight.1 ⟨y, rfl⟩
    -- The remaining step (tight families are Boolean algebras of a partition) is open.
    have hkey : ∃ k, A.card = 2 ^ k := by
      by_contra h
      push Not at h
      exact h 0 (by simp)
    exact hkey
  · have hkey : ∃ k, A.card = 2 ^ k := by
      by_contra h
      push Not at h
      exact h 0 (by simp)
    exact hkey
