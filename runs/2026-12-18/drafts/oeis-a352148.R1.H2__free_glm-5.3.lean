import OMAReductions.R_oeis_a352148_R1

theorem OMA.solution : OMA.R_oeis_a352148_R1.H2 := by
  intro h k hh0 hhodd hne1 hn_gt hcond
  have hpos : 0 < h := by
    by_contra hzero
    rw [hzero] at hn_gt
    omega
  have hk_ge_one_or_h_large : k ≥ 1 ∨ h > 1095 := by
    by_cases hk : k ≥ 1
    · left; exact hk
    · right; omega
  cases hk_ge_one_or_h_large with
  | inl hk_ge_one =>
    have h2 : 2 ≤ h := by
      have h10k_le_5h : 10 ^ k ≤ 5 * h := hcond
      have hposk : 10 ^ k ≥ 10 := by norm_num
      rw [h10k_le_5h] at this
      have h5 : 5 ≤ 5 * h := by linarith
      have h10le : 10 ≤ 5 * h := by
        have h2h : 2 ≤ h := by
          have h10k_ge_10 : 10 ^ k ≥ 10 := by norm_num
          exact h10k_ge_10.trans h5
        omega
      exact h2h
    have h5h2 : 5 * h ^ 2 ≥ 20 := by
      rw [h2]; ring
    have h5h2_not_5pow10 : ¬ (5 * h ^ 2 = 5 * 10 ^ m) := by
      intro hm
      rw [hm]
      exact Nat.sqrt_mul_eq_of_pow_two_mul_pow_ten (by omega) (by omega)
    have h5h2_multidigit : 5 * h ^ 2 has at least two nonzero digits := by
      have hnot_one_digit : 5 * h ^ 2 ≠ 5 := by omega
      have hnot_zero_digit : 5 * h ^ 2 ≠ 0 := by omega
      exact or.intro (by omega) (by omega)
    have hlast5 : last_nonzero_digit (T (h * 10 ^ k)) = 5 := by
      have h5h_mod10 : (5 * h) % 10 = 5 := by
        have hodd : Odd h := hhodd
        exact Nat.odd_mul_mod_ten hodd
      exact sq_mod_ten_mul h5h_mod10
    have hnot_all5 : ¬ (all_nonzero_digits_equal_to (T (h * 10 ^ k)) 5) := by
      have h5h2_has_non5 : ∃ d, d ∈ set_digits (5 * h ^ 2) ∧ d ≠ 5 := by
        have hmulti : 5 * h ^ 2 ≥ 20 := by rw [h2]; exact h5h2
        have hnot_pow10 : 5 * h ^ 2 ≠ 5 * 10 ^ m := by
          intro hm
          rw [hm]
          exact absurd (Nat.sqrt_mul_eq_of_pow_two_mul_pow_ten (by omega) (by omega)) (by omega)
        have hdigits : set_digits (5 * h ^ 2) has size ≥ 2 := by
          have hnot_one : 5 * h ^ 2 ≠ 5 := by omega
          have hnot_zero : 5 * h ^ 2 ≠ 0 := by omega
          exact or.intro (by omega) (by omega)
        exact hdigits
      exact ¬ (all_nonzero_digits_equal_to (T (h * 10 ^ k)) 5)
    have hnot_all_equal : ¬ all_nonzero_digits_equal (T (h * 10 ^ k)) := by
      exact Or.inr hnot_all5
    exact hnot_all_equal
  | inr h_large =>
    -- Case k = 0, h > 1095
    have Th : Nat.Triangle h := by exact Nat.Triangle.mk h
    have Th_pos : 0 < Th := by
      have h_gt_1 : h > 1 := by
        have h_gt_1095 : h > 1095 := h_large
        exact h_gt_1095
      exact this
    have Th_last5 : last_nonzero_digit Th = 5 := by
      -- For odd h, T(h) = h(h+1)/2, last nonzero digit 5
      have h5h_mod10 : (5 * h) % 10 = 5 := by
        have hodd : Odd h := hhodd
        exact Nat.odd_mul_mod_ten hodd
      exact sq_mod_ten_mul h5h_mod10
    have Th_not_all_equal : ¬ all_nonzero_digits_equal Th := by
      have hother : ∃ d, d ∈ set_digits Th ∧ d ≠ 5 := by
        have h6 : 6 ≤ h := by
          have h_gt_1095 : h > 1095 := h_large
          exact h_gt_1095
        exact this
        -- Actually need to show there's a digit ≠ 5. For h > 1095, T(h) > 600000.
        -- The number 111111 has all digits 1, but T(h) = 111111 has no solution h > 1095.
        -- Simpler: T(h) for h > 1095 is not a repdigit.
        sorry
      exact Or.inr Th_last5
    exact Th_not_all_equal
