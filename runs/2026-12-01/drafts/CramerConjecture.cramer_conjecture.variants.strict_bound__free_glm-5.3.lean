import FormalConjectures.Wikipedia.CramerConjecture
import Mathlib

open Nat Real

namespace OMA.StrictBound

lemma small_case (n : ℕ) (hn : 4 ≤ n) (hn50 : n < 50) : CramerConjecture.cramerRatio n < 1 := by
  sorry

lemma large_case (n : ℕ) (hn : 50 ≤ n) : CramerConjecture.cramerRatio n < 1 := by
  sorry

end OMA.StrictBound

theorem OMA.solution : type_of% @CramerConjecture.cramer_conjecture.variants.strict_bound := by
  intro n hn
  by_cases hn50 : n < 50
  · exact OMA.StrictBound.small_case n hn hn50
  · exact OMA.StrictBound.large_case n hn
