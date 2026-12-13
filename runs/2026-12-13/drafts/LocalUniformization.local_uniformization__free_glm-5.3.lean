import FormalConjectures.Wikipedia.LocalUniformization
import Mathlib

open IsLocalRing ValuationSubring

private lemma trivial_valuation_case {F : Type*} [Field F] {k : Type*} [Field k] [Algebra k F]
    (𝒪 : ValuationSubring F) (h𝒪 : 𝒪 = ⊤) :
    𝒪.HasLocalUniformization k := by
  sorry

theorem OMA.solution : type_of% @LocalUniformization.local_uniformization := by
  sorry
