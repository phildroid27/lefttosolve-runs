import OMAReductions.R_oeis_a216590_R1

open OMA.R_oeis_a216590_R1 OMA.S_oeis_a216590

theorem OMA.solution : OMA.R_oeis_a216590_R1.H2 := by
  unfold OMA.R_oeis_a216590_R1.H2
  intro p hp hpp
  have hp' : 5082095280 ≤ p := by omega
  have hdiv : 1 ≤ p / 1470 := by
    have h : 1470 ≤ p := by omega
    exact (Nat.one_le_div_iff (by norm_num)).mpr h
  refine ⟨1, Finset.mem_Icc.mpr ⟨by norm_num, hdiv⟩, ?_⟩
  intro i hi
  have hi' : 1 ≤ i ∧ i ≤ 7 := Finset.mem_Icc.mp hi
  have hsub : i * (210 * 1) ≤ p := by
    have h : i * (210 * 1) ≤ 1470 := by
      calc
        i * (210 * 1) = i * 210 := by norm_num
        _ ≤ 7 * 210 := Nat.mul_le_mul_right 210 hi'.2
        _ = 1470 := by norm_num
    omega
  have hpos : 0 < p - i * (210 * 1) := by
    have h : i * (210 * 1) < p := by
      have hle : i * (210 * 1) ≤ 1470 := by
        calc
          i * (210 * 1) = i * 210 := by norm_num
          _ ≤ 7 * 210 := Nat.mul_le_mul_right 210 hi'.2
          _ = 1470 := by norm_num
      omega
    omega
  have hne : p - i * (210 * 1) ≠ p := by
    have hlt : p - i * (210 * 1) < p := by
      apply Nat.sub_lt
      · omega
      · have : 0 < i * (210 * 1) := by
          have : 0 < i := by omega
          positivity
        exact this
    exact ne_of_lt hlt
  have hprime : Nat.Prime p := hpp
  have hnotunit : ¬ IsUnit p := by
    exact not_isUnit_of_natPrime hprime
  have hdiv : ∀ a b : ℕ, p ∣ a * b → p ∣ a ∨ p ∣ b := by
    exact (Nat.prime_iff.mp hpp).2
  exact Nat.prime_of_dvd_of_prime hprime hne hpos hsub hnotunit hdiv
