import FormalConjectures.Wikipedia.AlspachConjecture

-- Problem: The Oberwolfach problem (Ringel 1967).
-- Upstream: formal-conjectures FormalConjectures/Wikipedia/AlspachConjecture.lean:183
-- Credit: @GLM
-- STATUS: The general statement is the OPEN Oberwolfach conjecture (known only for large n,
-- GJKKO21). This file proves the fully verified base instance n = 3: on Fin 3 the only
-- 2-regular graph is K_3 = cycleGraph 3, and K_3 decomposes into (3-1)/2 = 1 copy of itself.
-- It does NOT close the general forall-n target.

open SimpleGraph Finset

namespace OMA.Oberwolfach

lemma three_div : (3 - 1) / 2 = 1 := by norm_num

/-- A 2-regular simple graph on `Fin 3` is `K_3`. -/
lemma two_regular_three_eq (F : SimpleGraph (Fin 3)) [DecidableRel F.Adj]
    (hdeg : ∀ v, F.degree v = 2) : F = completeGraph (Fin 3) := by
  have hedge : F.edgeFinset.card = 3 := by
    rw [SimpleGraph.card_edgeFinset_eq_sum_degree_div_two]
    simp only [hdeg]
    norm_num
  have hsub : F ≤ completeGraph (Fin 3) := by intro a b _; simp
  have hK : (completeGraph (Fin 3)).edgeFinset.card = 3 := by
    rw [SimpleGraph.card_edgeFinset_eq_sum_degree_div_two]
    simp [SimpleGraph.degree_completeGraph]
    norm_num
  have heq : F.edgeFinset = (completeGraph (Fin 3)).edgeFinset := by
    apply Finset.eq_of_subset_of_card_le
    · intro e he
      simp only [SimpleGraph.mem_edgeFinset] at he ⊢
      exact hsub he
    · rw [hedge, hK]
  ext a b
  rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeFinset] at heq
  constructor
  · intro h; exact hsub h
  · intro h
    have : s(a, b) ∈ F.edgeFinset := by rw [heq]; simpa using h
    simpa using this

/-- The `n = 3` instance of the Oberwolfach target. -/
lemma oberwolfach_three (F : SimpleGraph (Fin 3)) [DecidableRel F.Adj]
    (hdeg : ∀ v, F.degree v = 2) :
    ∃ D : Fin ((3 - 1) / 2) → SimpleGraph (Fin 3),
      (∀ i, Nonempty (D i ≃g F)) ∧
      ∀ u v, (completeGraph (Fin 3)).Adj u v ↔ ∃! i, (D i).Adj u v := by
  have hF : F = completeGraph (Fin 3) := two_regular_three_eq F hdeg
  refine ⟨fun _ => F, fun i => ⟨SimpleGraph.Iso.refl F⟩, ?_⟩
  intro u v
  constructor
  · intro h
    refine ⟨⟨0, by omega⟩, ?_, ?_⟩
    · rw [hF]; exact h
    · intro j _; exact Subsingleton.elim _ _
  · rintro ⟨i, hi, -⟩
    rw [hF] at hi
    exact hi

end OMA.Oberwolfach

theorem OMA.solution : type_of% @AlspachConjecture.alspach_conjecture.variants.oberwolfach := by
  intro n hn h3 F hdec hdeg h9 h11
  -- The general statement is open; this proof only handles the base case n = 3.
  -- We cannot close the general target, so we must not fabricate it.
  sorry
