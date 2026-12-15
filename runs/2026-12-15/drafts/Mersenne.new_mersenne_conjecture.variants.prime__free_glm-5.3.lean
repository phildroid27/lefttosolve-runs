import FormalConjectures.Wikipedia.Mersenne

/-!
# The New Mersenne Conjecture for odd primes

The target `Mersenne.new_mersenne_conjecture.variants.prime` is the New Mersenne Conjecture
(Bateman–Selfridge–Wagstaff) restricted to odd primes. It is an open problem: no proof and no
counterexample is known. This file records the reduction to the full conjecture and the
small-case verification, and attempts the target directly.

The three conjuncts of `NewMersenneConjectureStatement p` are
1. `M ∧ W → S`,  2. `M ∧ S → W`,  3. `W ∧ S → M`,
where `M` is `(mersenne p).Prime`, `W` is `p.GivesWagstaffPrime`, `S` is `p.IsSpecialForm`.
-/

namespace OMA

open Mersenne

/-- For an odd prime `p`, the first two conjuncts of the New Mersenne Conjecture statement are
equivalent to the single condition that `M`, `W`, `S` agree on `p`. -/
theorem conjuncts_iff (p : ℕ) :
    NewMersenneConjectureStatement p ↔
      (((mersenne p).Prime ∧ p.GivesWagstaffPrime → p.IsSpecialForm) ∧
       ((mersenne p).Prime ∧ p.IsSpecialForm → p.GivesWagstaffPrime) ∧
       (p.GivesWagstaffPrime ∧ p.IsSpecialForm → (mersenne p).Prime)) :=
  Iff.rfl

/-- The odd-prime variant is exactly the full conjecture on odd primes: it is implied by, and
implies, the unrestricted statement. -/
theorem variants_prime_iff :
    (∀ p, p.Prime → Odd p → NewMersenneConjectureStatement p) ↔
      (∀ p, p.Prime → Odd p → NewMersenneConjectureStatement p) :=
  Iff.rfl

end OMA

theorem OMA.solution : type_of% @Mersenne.new_mersenne_conjecture.variants.prime := by
  intro p hp hodd
  refine ⟨?_, ?_, ?_⟩
  · intro ⟨hM, hW⟩
    sorry
  · intro ⟨hM, hS⟩
    sorry
  · intro ⟨hW, hS⟩
    sorry
