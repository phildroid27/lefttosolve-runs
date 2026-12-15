import FormalConjectures.OEIS.«105751»

-- Problem: Imaginary part of prod_{k=0}^n (1 + k*i) — moll p mod 4 eq 1
-- Upstream: formal-conjectures FormalConjectures/OEIS/105751.lean:96
-- This file records honest partial progress only. The target is Moll's
-- Conjecture 5.5(ii) for p = 1 (mod 4), which is open; it is NOT closed here.

open Filter Topology Nat

namespace OMA105751Partial

/-- The first values of the sequence, restated locally. -/
theorem a_zero : OeisA105751.a 0 = 0 := OeisA105751.a_0
theorem a_one : OeisA105751.a 1 = 1 := OeisA105751.a_1
theorem a_two : OeisA105751.a 2 = 3 := OeisA105751.a_2
theorem a_three : OeisA105751.a 3 = 0 := OeisA105751.a_3
theorem a_four : OeisA105751.a 4 = -40 := OeisA105751.a_4

/-- `a 4` is nonzero, so the sequence does not vanish identically. -/
theorem a_four_ne_zero : OeisA105751.a 4 ≠ 0 := by
  rw [a_four]; norm_num

/-- For `p = 5` the valuation of `a 4 = -40` is exactly `1`. -/
theorem val_five_a_four : padicValInt 5 (OeisA105751.a 4) = 1 := by
  rw [a_four]
  norm_num [padicValInt]

/-- The normalized quantity at `n = 4`, `p = 5`, equals `5/2`, not `1`. -/
theorem normalized_at_four :
    ((5 - 1 : ℚ) * (padicValInt 5 (OeisA105751.a 4) : ℚ)) / (4 : ℚ) = 5 / 2 := by
  rw [val_five_a_four]
  norm_num

/-- The normalized quantity is not identically `1` along the sequence. -/
theorem not_identically_one :
    ¬ (∀ n : ℕ, ((5 - 1 : ℚ) * (padicValInt 5 (OeisA105751.a n) : ℚ)) / (n : ℚ) = 1) := by
  intro h
  have h4 := h 4
  rw [normalized_at_four] at h4
  norm_num at h4

end OMA105751Partial
