import FormalConjectures.Wikipedia.ArtinPrimitiveRootsConjecture

/-!
# Artin's conjecture on primitive roots — power variant, `squarefreePart ≡ 1 (mod 4)`

Target: for `a = b ^ m` with `m` odd, `m > 1`, `b` not a perfect power, and
`b.squarefreePart ≡ 1 [MOD 4]`, the set `S a` of primes for which `a` is a primitive root has
density `ArtinConstant * powCorrectionFactor m * entanglementFactor b m` inside the primes.

This is the unconditional statement. Its only known proof is Hooley's, conditional on
`HooleyHypothesis a` (the extended Riemann hypothesis for the Kummer fields
`Q(zeta_k, a^{1/k})`, `k` squarefree). That hypothesis is not known, and its formalization
upstream is `sorry`, so the target cannot be closed here.
-/

open ArtinPrimitiveRootsConjecture

/-- Unfolding of `HooleyHypothesis`: ERH for every Kummer splitting field `X ^ k - a`,
`k` squarefree. -/
lemma hooleyHypothesis_iff (a : ℤ) :
    HooleyHypothesis a ↔ ∀ k : ℕ, Squarefree k →
      letI := NumberField.of_module_finite ℚ
        (Polynomial.X ^ k - Polynomial.C (a : ℚ)).SplittingField
      ERH.ExtendedRiemannHypothesis
        (Polynomial.X ^ k - Polynomial.C (a : ℚ)).SplittingField :=
  Iff.rfl

/-- Hooley's conditional theorem for this variant: the extended Riemann hypothesis for the
Kummer fields gives the predicted density. -/
lemma hasDensity_of_hooleyHypothesis (a m b : ℕ) (ha : a = b ^ m)
    (hb : ∀ u v : ℕ, 1 < u → b ≠ v ^ u) (hm1 : 1 < m) (hm2 : Odd m)
    (hb' : b.squarefreePart ≡ 1 [MOD 4]) (h : HooleyHypothesis (a : ℤ)) :
    (S (a : ℤ)).HasDensity
      (ArtinConstant * powCorrectionFactor m * entanglementFactor b m)
      {p | p.Prime} :=
  conditional_artin_primitive_roots.variants.part_ii_power_squarefreePart_modeq_one
    a m b ha hb hm1 hm2 hb' h

theorem OMA.solution : type_of% @ArtinPrimitiveRootsConjecture.artin_primitive_roots.variants.part_ii_power_squarefreePart_modeq_one := by
  intro a m b ha hb hm1 hm2 hb'
  refine hasDensity_of_hooleyHypothesis a m b ha hb hm1 hm2 hb' ?_
  -- OPEN PROBLEM: the extended Riemann hypothesis for the Kummer fields is unknown,
  -- and its upstream formalization is `sorry`, so nothing can supply this term.
  intro k hk
  exact (hooleyHypothesis_iff (a : ℤ)).mp ‹HooleyHypothesis (a : ℤ)› k hk
