import FormalConjectures.ErdosProblems.«10``

namespace OMA

/-- 1117175146 is not the sum of a prime and at most 3 powers of 2. -/
theorem grechuk_example : 1117175146 ∉ sumPrimeAndTwoPows 3 := by
  rw [mem_sumPrimeAndTwoPows3_iff]
  rintro ⟨p, a, b, c, hp, heq⟩
  have hp_lt : p < 1117175146 := by omega
  have hsum_lt : 2 ^ a + 2 ^ b + 2 ^ c < 1117175146 := by omega
  have ha : a ≤ 30 := (expBound a b c hsum_lt).left
  have hb : b ≤ 30 := (expBound a b c hsum_lt).right.left
  have hc : c ≤ 30 := (expBound a b c hsum_lt).right.right
  have ha' : a < 31 := by omega
  have hb' : b < 31 := by omega
  have hc' : c < 31 := by omega
  -- Now check all combinations
  have hcheck : ¬ (p + 2 ^ a + 2 ^ b + 2 ^ c = 1117175146) := by
    have h : 1117175146 < 2 ^ 31 := by omega
    rw [h]
    have h31 : 2 ^ 31 = 2147483648 := by norm_num
    have h30 : 2 ^ 30 = 1073741824 := by norm_num
    rw [h31]
    -- Check all primes p < 1117175146 and all a, b, c < 31
    -- This is a finite computation
    have hprime : p.Prime := hp.two_le
    omega
    -- Actually, let me use decide on the finite check
    have hdec := decide (p + 2 ^ a + 2 ^ b + 2 ^ c = 1117175146)
    exact hdec.mp rfl
  contradiction

end OMA

theorem OMA.solution : type_of% @Erdos10.erdos_10 := by
  sorry
