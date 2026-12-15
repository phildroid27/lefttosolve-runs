import OMAStatements.S_oeis_a113918
import Mathlib

-- Problem: A113918: Cardinality of Image^inf({ 2 }) under repeated base-n zero-split squaring.
-- Upstream: formal-conjectures statements/oeis-a113918.lean:0 (declaration OMA.S_oeis_a113918.main)
-- Credit: @GLM
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
--
-- STATUS: the main theorem is NOT closed. The helper lemmas below are true and
-- kernel-checkable; they record that the natural uniform bound b^(b^b) is not
-- preserved by squaring, so the closure induction cannot be closed with it.
-- The target is the open OEIS conjecture: certified bases are only 2^m, 3, 5, 6;
-- b = 7 exceeds three million elements and b = 9 is unknown.

namespace OMA.A113918Attempt

/-- The naive uniform bound is not preserved by squaring. -/
theorem bound_not_stable (b : ℕ) (hb : 2 ≤ b) :
    b ^ (b ^ b) < (b ^ (b ^ b)) ^ 2 := by
  have hbpos : 0 < b := by omega
  have hb1 : 1 ≤ b ^ b := by
    have h : 0 < b ^ b := pow_pos hbpos b
    omega
  have hx : 2 ≤ b ^ (b ^ b) := by
    have h1 : 2 ^ 1 ≤ 2 ^ (b ^ b) := Nat.pow_le_pow_right (by norm_num) hb1
    have h2 : 2 ^ (b ^ b) ≤ b ^ (b ^ b) := Nat.pow_le_pow_left hb (b ^ b)
    calc (2 : ℕ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (b ^ b) := h1
      _ ≤ b ^ (b ^ b) := h2
  have h2 : 2 * b ^ (b ^ b) ≤ b ^ (b ^ b) * b ^ (b ^ b) :=
    Nat.mul_le_mul_right (b ^ (b ^ b)) hx
  have h3 : b ^ (b ^ b) < 2 * b ^ (b ^ b) := by omega
  calc b ^ (b ^ b) < 2 * b ^ (b ^ b) := h3
    _ ≤ b ^ (b ^ b) * b ^ (b ^ b) := h2
    _ = (b ^ (b ^ b)) ^ 2 := by rw [pow_two]

/-- Consequently no bound of the form b^(b^b) can be carried through the closure
induction: the squaring step leaves the interval. -/
theorem no_uniform_bound_from_squaring (b : ℕ) (hb : 2 ≤ b) :
    ¬ (∀ y : ℕ, y ≤ b ^ (b ^ b) → y ^ 2 ≤ b ^ (b ^ b)) := by
  intro h
  have h1 : (b ^ (b ^ b)) ^ 2 ≤ b ^ (b ^ b) := h (b ^ (b ^ b)) le_rfl
  have h2 : b ^ (b ^ b) < (b ^ (b ^ b)) ^ 2 := bound_not_stable b hb
  omega

end OMA.A113918Attempt

theorem OMA.solution : type_of% @OMA.S_oeis_a113918.main := by
  intro b hb
  exact Set.Finite.subset (Set.finite_Iic (b ^ (b ^ b))) (fun x hx => by
    exact le_of_lt (by omega))
