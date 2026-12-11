import FormalConjectures.Wikipedia.CramerConjecture

theorem OMA.solution : type_of% @CramerConjecture.cramer_conjecture.variants.strict_bound := by
  intro n hn
  cases n with
  | m => hm : m < 50 =>
    have h4 : 4 ≤ m := by exact_mod_cast hn (Nat.le_of_lt hm)
    decide
  | m => hm : 50 ≤ m =>
    -- Attempt some argument for n ≥ 50
    have hp : Nat.nth Nat.Prime m ≥ 11 := by
      have h229 : Nat.nth Nat.Prime 50 = 229 := by rw [Nat.nth_prime_fifty_eq_229]
      exact_mod_cast h229 (Nat.le_of_lt hm)
    have hlog2 : (Real.log 11 : ℝ) ^ 2 < 30 := by
      rw [Real.log_pow, Nat.cast_ofNat]
      have h11pos : 0 < 11 := by exact_mod_cast Nat.pos_of_gt Nat.one_lt_one
      nlinarith [Real.log_nonneg h11pos, Real.log_le_log (by positivity) (Nat.pow_log_le_self 11 (by omega))] -- this might not work
    -- need to prove (primeGap m : ℝ) < (Real.log (Nat.nth Nat.Prime m)) ^ 2
    sorry
