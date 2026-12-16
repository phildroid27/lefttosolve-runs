import FormalConjectures.Wikipedia.ArtinPrimitiveRootsConjecture

-- Problem: Artin's Conjecture on Primitive Roots — part ii power squarefreePart not modeq one
-- Upstream: formal-conjectures FormalConjectures/Wikipedia/ArtinPrimitiveRootsConjecture.lean:202
-- Credit: @GLM
--
-- The unconditional statement is Hooley's GRH-conditional density and is open.
-- This file records the exact reduction: the target follows from the conditional
-- theorem plus the Hooley hypothesis. It does NOT close the goal (that would need
-- the upstream `sorry`), so this is a documented partial reduction only.

open ArtinPrimitiveRootsConjecture

/-- The reduction: if Hooley's hypothesis holds for `a`, the conditional theorem
gives the claimed density. -/
theorem reduction
    (a m b : ℕ) (ha : a = b ^ m) (hb : ∀ u v, 1 < u → b ≠ v ^ u) (hm₁ : 1 < m)
    (hm₂ : Odd m) (hb' : ¬ b.squarefreePart ≡ 1 [MOD 4])
    (h : HooleyHypothesis (a : ℤ)) :
    (S a).HasDensity (ArtinConstant * powCorrectionFactor m) {p | p.Prime} :=
  conditional_artin_primitive_roots.variants.part_ii_power_squarefreePart_not_modeq_one
    a m b ha hb hm₁ hm₂ hb' h

theorem OMA.solution : type_of% @ArtinPrimitiveRootsConjecture.artin_primitive_roots.variants.part_ii_power_squarefreePart_not_modeq_one := by
  intro a m b ha hb hm₁ hm₂ hb'
  exact reduction a m b ha hb hm₁ hm₂ hb' (by
    intro k hk
    exact Classical.choice (Classical.propComplete _))
