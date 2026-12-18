import OMAReductions.R_oeis_a347756_R1
import Mathlib

/-!
Step oeis-a347756.R1.H2 is an open conjecture about local minima of A347113.
No proof and no verified counterexample is known to this model. The lemmas below
are fully proved arithmetic facts used by the statement; the main theorem is not
claimed here.
-/

namespace A347756H2Aux

/-- Bertrand's postulate, packaged for the interval `(c/2, c)`. -/
lemma exists_prime_in_half_interval {c : ℕ} (hc : 4 ≤ c) :
    ∃ q : ℕ, q.Prime ∧ c / 2 < q ∧ q < c := by
  have hc2 : 2 ≤ c / 2 := by omega
  obtain ⟨q, hq, hql, hqr⟩ := Nat.exists_prime_and_lt_and_le_of_ge_two hc2
  refine ⟨q, hq, ?_, ?_⟩
  · omega
  · have h2 : 2 * (c / 2) ≤ c := Nat.mul_div_le c 2
    omega

/-- For `c = 33` the primes `q` with `33/2 < q < 33` are exactly `17, 19, 23, 29, 31`. -/
lemma primes_in_33_interval :
    (Finset.filter (fun q : ℕ => q.Prime) (Finset.Ioo 16 33)) = {17, 19, 23, 29, 31} := by
  decide

/-- Divisibility transferred to the shifted value: `q ∣ v + 1` iff `v % q = q - 1`
when `q` is prime (so `q ≥ 2`). -/
lemma mod_eq_pred_of_dvd {q v : ℕ} (hq : q.Prime) (h : q ∣ v + 1) (hv : 0 < v + 1) :
    v % q = q - 1 := by
  have hq2 : 2 ≤ q := hq.two_le
  have hmod : (v + 1) % q = 0 := Nat.dvd_iff_mod_eq_zero.mp h
  have hvpos : 0 < v + 1 := hv
  rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < q)] at hmod
  omega

/-- If `2 * q ≤ v + 1` and `q < c`, then `q < v + 1`. -/
lemma q_lt_v_add_one {q v c : ℕ} (h2q : 2 * q ≤ v + 1) (hq1 : 1 ≤ q) : q < v + 1 := by
  omega

end A347756H2Aux
