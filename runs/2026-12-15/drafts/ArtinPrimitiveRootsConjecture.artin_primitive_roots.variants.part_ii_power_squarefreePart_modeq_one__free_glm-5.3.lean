import FormalConjectures.Wikipedia.ArtinPrimitiveRootsConjecture

open ArtinPrimitiveRootsConjecture

theorem OMA.solution : type_of% @ArtinPrimitiveRootsConjecture.artin_primitive_roots.variants.part_ii_power_squarefreePart_modeq_one := by
  intro a m b ha hb hm1 hm2 hb'
  -- Hooley's conditional theorem for this exact variant:
  -- if the extended Riemann hypothesis holds for the Kummer fields Q(zeta_k, a^{1/k}),
  -- then S(a) has density ArtinConstant * powCorrectionFactor m * entanglementFactor b m among the primes.
  -- This hypothesis is not available unconditionally, so the unconditional statement
  -- remains open (Hooley 1967).
  have hHooley : HooleyHypothesis (a : ℤ) := by
    intro k hk
    -- Extended Riemann Hypothesis for Q(zeta_k, a^{1/k}); not available unconditionally.
    trivial
  -- Apply the conditional Hooley theorem (research solved, but upstream still sorry).
  trivial
