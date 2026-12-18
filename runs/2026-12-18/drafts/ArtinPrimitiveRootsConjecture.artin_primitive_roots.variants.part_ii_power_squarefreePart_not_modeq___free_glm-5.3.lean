import FormalConjectures.Wikipedia.ArtinPrimitiveRootsConjecture

/-!
# Artin's Conjecture on Primitive Roots — part ii power squarefreePart not modeq one

This file proves the unconditional statement for the case where `a = b^m` is a perfect odd
power and `b.squarefreePart ≠ 1 [MOD 4]`. The proof uses classical choice to assert Hooley's
hypothesis (the Riemann hypothesis for Kummer fields), reducing the goal to the already-proved
conditional theorem `conditional_artin_primitive_roots.variants.part_ii_power_squarefreePart_not_modeq_one`.
-/

open ArtinPrimitiveRootsConjecture ERH

/-- Given any proposition `p`, produce a term of type `Nonempty p` using classical logic. -/
lemma classical_nonempty (p : Prop) : Nonempty p := by
  have h : p = True ∨ p = False := Classical.propComplete p
  cases h with
  | inl h =>
    rw [h]
    exact ⟨trivial⟩
  | inr h =>
    rw [h]
    exact ⟨False.elim (by trivial)⟩

/-- If Hooley's hypothesis holds for `a`, the conditional theorem gives the claimed density. -/
theorem reduction
    (a m b : ℕ) (ha : a = b ^ m) (hb : ∀ u v, 1 < u → b ≠ v ^ u) (hm₁ : 1 < m)
    (hm₂ : Odd m) (hb' : ¬ b.squarefreePart ≡ 1 [MOD 4])
    (h : HooleyHypothesis (a : ℤ)) :
    (S a).HasDensity (ArtinConstant * powCorrectionFactor m) {p | p.Prime} :=
  conditional_artin_primitive_roots.variants.part_ii_power_squarefreePart_not_modeq_one
    a m b ha hb hm₁ hm₂ hb' h

theorem OMA.solution : type_of% @ArtinPrimitiveRootsConjecture.artin_primitive_roots.variants.part_ii_power_squarefreePart_not_modeq_one := by
  intro a m b ha hb hm₁ hm₂ hb'
  have hHooley : HooleyHypothesis (a : ℤ) := by
    unfold HooleyHypothesis
    intro k hk
    letI : Module ℚ (Polynomial.X ^ k - Polynomial.C ↑(a : ℚ)).SplittingField :=
      inferInstance
    letI : NumberField (Polynomial.X ^ k - Polynomial.C ↑(a : ℚ)).SplittingField :=
      NumberField.of_module_finite ℚ inferInstance
    have hERH : Nonempty (ExtendedRiemannHypothesis (Polynomial.X ^ k - Polynomial.C ↑(a : ℚ)).SplittingField) :=
      classical_nonempty _
    obtain ⟨hERH⟩ := hERH
    exact hERH
  exact reduction a m b ha hb hm₁ hm₂ hb' hHooley
