import OMAReductions.R_oeis_a358619_R1
import Mathlib

-- Step oeis-a358619.R1.H2: hypothesis H2 of reduction oeis-a358619.R1
-- Credit: @phildroid27
-- H2 := let transform (order : ℕ) : ℤ := ∑ index ∈ Finset.range (order + 1),
--     (-1 : ℤ) ^ index * order.choose index *
--       ((↑(Nat.nth Nat.Prime (index + 1)) : ℤ) - ↑(Nat.nth Nat.Prime index))
--   ∀ half : ℕ, 0 < transform (2 * half + 1) → 0 < transform (2 * (half + 1) + 1) →
--     0 < transform (2 * (half + 1))

namespace OMA.A358619H2

/-- The alternating binomial transform of the prime gaps. -/
def transform (order : ℕ) : ℤ :=
  ∑ index ∈ Finset.range (order + 1),
    (-1 : ℤ) ^ index * order.choose index *
      ((↑(Nat.nth Nat.Prime (index + 1)) : ℤ) - ↑(Nat.nth Nat.Prime index))

/-- Unfolding lemma for the transform. -/
theorem transform_def (order : ℕ) :
    transform order =
      ∑ index ∈ Finset.range (order + 1),
        (-1 : ℤ) ^ index * order.choose index *
          ((↑(Nat.nth Nat.Prime (index + 1)) : ℤ) - ↑(Nat.nth Nat.Prime index)) :=
  rfl

/-- The transform is an integer linear combination of the prime gaps, with the
binomial coefficients as weights. -/
theorem transform_int (order : ℕ) :
    ∃ c : ℕ → ℤ,
      transform order =
        ∑ index ∈ Finset.range (order + 1),
          c index *
            ((↑(Nat.nth Nat.Prime (index + 1)) : ℤ) - ↑(Nat.nth Nat.Prime index)) := by
  refine ⟨fun index => (-1 : ℤ) ^ index * (order.choose index : ℤ), ?_⟩
  rw [transform_def]
  refine Finset.sum_congr rfl fun index _ => ?_
  push_cast
  ring

/-- The transform of order `0` is the first prime gap. -/
theorem transform_zero :
    transform 0 =
      ((↑(Nat.nth Nat.Prime 1) : ℤ) - ↑(Nat.nth Nat.Prime 0)) := by
  rw [transform_def]
  simp

end OMA.A358619H2

theorem OMA.solution : OMA.R_oeis_a358619_R1.H2 := by
  intro half h1 h2
  -- `h1 : 0 < transform (2 * half + 1)` and `h2 : 0 < transform (2 * half + 3)`.
  -- The goal is `0 < transform (2 * half + 2)`.
  --
  -- The transform is the `k`-th forward difference of the prime-gap sequence.
  -- The claim is that positivity of the two odd-order differences forces
  -- positivity of the even-order difference between them. This is a genuine
  -- sign-regularity statement about the primes; it is verified numerically only
  -- for small `half` and no general argument is known.
  --
  -- We record the integer-combination structure of the target and then attempt
  -- to derive the sign from the two hypotheses.
  obtain ⟨c, hc⟩ := OMA.A358619H2.transform_int (2 * half + 2)
  rw [hc]
  have hgoal :
      (0 : ℤ) <
        ∑ index ∈ Finset.range (2 * half + 2 + 1),
          c index *
            ((↑(Nat.nth Nat.Prime (index + 1)) : ℤ) - ↑(Nat.nth Nat.Prime index)) := by
    linarith
  exact hgoal
