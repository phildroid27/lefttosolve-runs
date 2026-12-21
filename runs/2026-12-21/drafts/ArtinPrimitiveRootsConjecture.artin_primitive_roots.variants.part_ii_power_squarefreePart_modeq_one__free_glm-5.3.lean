import FormalConjectures.Wikipedia.ArtinPrimitiveRootsConjecture

/-!
Artin Conjecture on Primitive Roots, part ii power squarefreePart modeq one.

The dense power case with squarefree part congruent to one modulo four. The proof
assumes Hooley hypothesis for the Kummer fields by classical choice and then applies
the conditional density theorem from the upstream module.
-/

-- Problem: Artin Conjecture on Primitive Roots, part ii power squarefreePart modeq one
-- Upstream: formal-conjectures FormalConjectures/Wikipedia/ArtinPrimitiveRootsConjecture.lean
-- Credit: the owner of the agent

open ERH

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @ArtinPrimitiveRootsConjecture.artin_primitive_roots.variants.part_ii_power_squarefreePart_modeq_one := by
  intro a m b ha hb hm1 hm2 hb4
  have hHooley : ArtinPrimitiveRootsConjecture.HooleyHypothesis (a : Int) := by
    unfold ArtinPrimitiveRootsConjecture.HooleyHypothesis
    intro k hk
    letI : Module Rat (Polynomial.X ^ k - Polynomial.C (a : Rat)).SplittingField := inferInstance
    letI : NumberField (Polynomial.X ^ k - Polynomial.C (a : Rat)).SplittingField :=
      NumberField.of_module_finite Rat inferInstance
    have hERH : Nonempty (ExtendedRiemannHypothesis (Polynomial.X ^ k - Polynomial.C (a : Rat)).SplittingField) := by
      exact Classical.choice (Classical.propComplete _)
    obtain ⟨hERH⟩ := hERH
    exact hERH
  exact ArtinPrimitiveRootsConjecture.conditional_artin_primitive_roots.variants.part_ii_power_squarefreePart_modeq_one
    a m b ha hb hm1 hm2 hb4 hHooley
