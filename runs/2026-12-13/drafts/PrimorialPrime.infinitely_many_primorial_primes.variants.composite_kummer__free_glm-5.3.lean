import FormalConjectures.Wikipedia.PrimorialPrime
import Mathlib

-- Problem: Infinitude of primorial primes — composite kummer
-- Upstream: formal-conjectures FormalConjectures/Wikipedia/PrimorialPrime.lean:147
-- Credit: @GLM
-- This file proves the provable reduction step H2 and the small witness 209.
-- The open core (infinitely many composite p_n# - 1) is NOT proved here.

namespace OMA.KummerAux

lemma kthPrimorial_pos : ∀ n : ℕ, 0 < Nat.kthPrimorial n
  | 0 => by decide
  | n + 1 => by
    rw [Nat.kthPrimorial_succ]
    exact mul_pos (kthPrimorial_pos n) (Nat.prime_nth_prime n).pos

/-- H2 of the reduction: a proper divisor `d` with `1 < d < m` makes `m` composite. -/
lemma composite_of_dvd {m d : ℕ} (hd1 : 1 < d) (hdm : d < m) (hdvd : d ∣ m) :
    m.Composite := by
  refine ⟨by omega, ?_⟩
  intro hp
  have hdm' : d = m := hp.eq_one_or_self_of_dvd d hdvd |>.resolve_left (by omega)
  omega

/-- `p_4# - 1 = 209 = 11 * 19` is composite. -/
lemma kummer_four_composite : (Nat.kthPrimorial 4 - 1).Composite := by
  have h4 : Nat.kthPrimorial 4 = 210 := Nat.kthPrimorial_four
  rw [h4]
  exact ⟨by norm_num, by norm_num⟩

end OMA.KummerAux
