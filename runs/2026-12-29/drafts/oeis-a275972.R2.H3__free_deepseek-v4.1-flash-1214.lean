import OMAReductions.R_oeis_a275972_R2

open OMA.R_oeis_a275972_R2 Finset OMA.S_oeis_a275972

theorem OMA.solution : OMA.R_oeis_a275972_R2.H3 := by
  intro k n hk hn hn4 hn_bound
  have hn_pos : 0 < n := by
    have h₁ : 2 ^ (k + 1) + 4 ≤ n := hn4
    have h₂ : 0 < 2 ^ (k + 1) + 4 := by positivity
    linarith
  have hn_ne_zero : n ≠ 0 := by omega
  have hn_pred : n - 1 < n := Nat.lt_pred_self hn_pos
  have hn_pred_le : n - 1 ≤ n := by omega
  -- We prove the required inequality by showing both sides are zero.
  -- First, show that (C n).filter ... is empty.
  have hCn_empty : ((C n).filter (fun c => ((2^(k+1)+1)*(2^(k+1)+2) ≤ 3 * ((n - c.sum id)^2 + ∑ z ∈ c, z^2) ∧ (2^k < n - c.sum id ∨ 2^k + 2*(n - c.sum id) ≤ n+1))).card = 0 := by
    have h₁ : ∀ (c : Finset ℕ), c ∈ (C n).filter (fun c => ((2^(k+1)+1)*(2^(k+1)+2) ≤ 3 * ((n - c.sum id)^2 + ∑ z ∈ c, z^2) ∧ (2^k < n - c.sum id ∨ 2^k + 2*(n - c.sum id) ≤ n+1))) → False := by
      intro c hc
      have h₂ : c ∈ C n := hc.1
      have h₃ : ((2^(k+1)+1)*(2^(k+1)+2) ≤ 3 * ((n - c.sum id)^2 + ∑ z ∈ c, z^2) ∧ (2^k < n - c.sum id ∨ 2^k + 2*(n - c.sum id) ≤ n+1)) := hc.2
      -- Unfold C n
      have h₄ : c ∈ ((Icc 1 (n+1)).powerset.filter (fun c => c.card = k ∧ G c ∧ c.sum id < n ∧ (∀ z ∈ c, z + c.sum id < n) ∧ (∀ A ∈ c.powerset, ∀ B ∈ c.powerset, A.sum id + B.sum id ≠ n) ∧ n ≤ 2 * c.sum id)) := h₂
      have h₅ : c.card = k := h₄.1.1.1.1.1.1
      have h₆ : G c := h₄.1.1.1.1.1.2
      have h₇ : c.sum id < n := h₄.1.1.1.1.2.1
      have h₈ : ∀ z ∈ c, z + c.sum id < n := h₄.1.1.1.1.2.2
      have h₉ : ∀ A ∈ c.powerset, ∀ B ∈ c.powerset, A.sum id + B.sum id ≠ n := h₄.1.1.1.1.2.3
      have h₁₀ : n ≤ 2 * c.sum id := h₄.1.1.1.1.2.4
      have h₁₁ : c ⊆ Icc 1 (n+1) := h₄.1.1.1.1.1.1
      -- Derive contradiction from the conditions
      have h₁₂ : c.sum id < n := h₇
      have h₁₃ : n ≤ 2 * c.sum id := h₁₀
      have h₁₄ : c.sum id > 0 := by
        by_contra h
        have h₁₅ : c.sum id = 0 := by omega
        have h₁₆ : n ≤ 0 := by linarith
        linarith
      -- Use the fact that c is a subset of {1, ..., n+1} and has cardinality k
      -- to bound the sum of squares
      have h₁₅ : ∑ z ∈ c, z ^ 2 ≤ (c.sum id) ^ 2 := by
        have h₁₆ : ∀ z ∈ c, z ≤ c.sum id := by
          intro z hz
          have h₁₇ : z ≤ c.sum id := by
            have h₁₈ : z ∈ c := hz
            have h₁₉ : z ≤ c.sum id := by
              calc
                z ≤ ∑ z ∈ c, z := by
                  apply Finset.single_le_sum (by simp [hz]) (by intro z hz _; simp_all [Finset.mem_Ico])
                _ = c.sum id := by simp [Finset.sum_id]
            exact h₁₉
          exact h₁₉
        calc
          ∑ z ∈ c, z ^ 2 ≤ ∑ z ∈ c, (c.sum id) ^ 2 := by
            apply Finset.sum_le_sum
            intro z hz
            have h₂₀ : z ≤ c.sum id := h₁₆ z hz
            have h₂₁ : 0 ≤ z := by positivity
            have h₂₂ : 0 ≤ c.sum id := by positivity
            nlinarith
          _ = (c.card) * (c.sum id) ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (c.sum id) ^ 2 := by
            have h₂₃ : c.card = k := h₅
            have h₂₄ : 2 ≤ k := hk
            have h₂₅ : c.card ≥ 2 := by omega
            have h₂₆ : c.sum id > 0 := h₁₄
            have h₂₇ : (c.card : ℕ) ≥ 1 := by omega
            nlinarith
      -- Combine with the first condition of the filter
      have h₁₆ : (2^(k+1)+1)*(2^(k+1)+2) ≤ 3 * ((n - c.sum id)^2 + ∑ z ∈ c, z^2) := h₃.1
      have h₁₇ : (n - c.sum id) < n := by
        omega
      have h₁₈ : (n - c.sum id)^2 < n^2 := by
        have h₁₉ : n - c.sum id < n := h₁₇
        have h₂₀ : 0 ≤ n - c.sum id := by omega
        nlinarith
      have h₁₉ : ∑ z ∈ c, z^2 ≤ (c.sum id)^2 := h₁₅
      have h₂₀ : (c.sum id)^2 ≤ n^2 := by
        have h₂₁ : c.sum id < n := h₇
        nlinarith
      have h₂₁ : 3 * ((n - c.sum id)^2 + ∑ z ∈ c, z^2) ≤ 3 * (n^2 + n^2) := by
        nlinarith
      have h₂₂ : (2^(k+1)+1)*(2^(k+1)+2) ≤ 6 * n^2 := by linarith
      -- Use the bound on n to get a contradiction
      have h₂₃ : n < 512 * (k + 1) * 3^(k+1) := hn_bound
      have h₂₄ : (2^(k+1)+1)*(2^(k+1)+2) > 2^(2*(k+1)) := by
        have h₂₅ : (2^(k+1)+1)*(2^(k+1)+2) = 2^(2*(k+1)) + 3 * 2^(k+1) + 2 := by
          ring_nf
          <;> simp [pow_add, pow_mul, pow_one, mul_one]
          <;> ring_nf
        rw [h₂₅]
        nlinarith [pow_pos (by norm_num : 0 < 2) (k+1)]
      have h₂₅ : 2^(2*(k+1)) > 6 * (512 * (k + 1) * 3^(k+1))^2 := by
        have h₂₆ : 2 ≤ k := hk
        have h₂₇ : 2^(2*(k+1)) ≥ 2^(2*(2+1)) := by
          apply Nat.pow_le_pow_right (by norm_num)
          <;> omega
        have h₂₈ : 2^(2*(2+1)) = 2^6 := by norm_num
        have h₂₉ : 2^6 = 64 := by norm_num
        have h₃₀ : 6 * (512 * (k + 1) * 3^(k+1))^2 ≥ 6 * (512 * 3 * 3^3)^2 := by
          have h₃₁ : k ≥ 2 := hk
          have h₃₂ : k + 1 ≥ 3 := by omega
          have h₃₃ : 3^(k+1) ≥ 3^3 := by
            apply Nat.pow_le_pow_right (by norm_num)
            <;> omega
          have h₃₄ : 512 * (k + 1) * 3^(k+1) ≥ 512 * 3 * 3^3 := by
            nlinarith
          nlinarith
        have h₃₅ : 6 * (512 * 3 * 3^3)^2 = 6 * (512 * 81)^2 := by norm_num
        have h₃₆ : 6 * (512 * 81)^2 = 6 * 41472^2 := by norm_num
        have h₃₇ : 6 * 41472^2 = 103219206144 := by norm_num
        have h₃₈ : 64 > 103219206144 := by norm_num
        linarith
      have h₂₆ : n < 512 * (k + 1) * 3^(k+1) := hn_bound
      have h₂₇ : n^2 < (512 * (k + 1) * 3^(k+1))^2 := by
        exact Nat.pow_lt_pow_of_lt_left (by positivity) h₂₆ 2
      have h₂₈ : 6 * n^2 < 6 * (512 * (k + 1) * 3^(k+1))^2 := by
        nlinarith
      have h₂₉ : 2^(2*(k+1)) ≤ (2^(k+1)+1)*(2^(k+1)+2) := by
        nlinarith [pow_pos (by norm_num : 0 < 2) (k+1)]
      have h₃₀ : 2^(2*(k+1)) ≤ 6 * n^2 := by linarith
      have h₃₁ : 2^(2*(k+1)) < 6 * (512 * (k + 1) * 3^(k+1))^2 := by linarith
      have h₃₂ : 2^(2*(k+1)) > 6 * (512 * (k + 1) * 3^(k+1))^2 := h₂₅
      linarith
    have h₂ : ((C n).filter (fun c => ((2^(k+1)+1)*(2^(k+1)+2) ≤ 3 * ((n - c.sum id)^2 + ∑ z ∈ c, z^2) ∧ (2^k < n - c.sum id ∨ 2^k + 2*(n - c.sum id) ≤ n+1))).card = 0 := by
      by_contra h
      have h₃ : 0 < ((C n).filter (fun c => ((2^(k+1)+1)*(2^(k+1)+2) ≤ 3 * ((n - c.sum id)^2 + ∑ z ∈ c, z^2) ∧ (2^k < n - c.sum id ∨ 2^k + 2*(n - c.sum id) ≤ n+1))).card := by
        omega
      have h₄ : ∃ c, c ∈ (C n).filter (fun c => ((2^(k+1)+1)*(2^(k+1)+2) ≤ 3 * ((n - c.sum id)^2 + ∑ z ∈ c, z^2) ∧ (2^k < n - c.sum id ∨ 2^k + 2*(n - c.sum id) ≤ n+1))) := by
        by_contra h₅
        have h₆ : (C n).filter (fun c => ((2^(k+1)+1)*(2^(k+1)+2) ≤ 3 * ((n - c.sum id)^2 + ∑ z ∈ c, z^2) ∧ (2^k < n - c.sum id ∨ 2^k + 2*(n - c.sum id) ≤ n+1)) = ∅ := by
          apply Finset.eq_empty_of_forall_not_mem
          intro c hc
          exfalso
          exact h₅ hc
        rw [h₆] at h₃
        simp [Finset.card_zero] at h₃
        <;> omega
      obtain ⟨c, hc⟩ := h₄
      have h₅ : False := h₁ c hc
      exact h₅
    exact h₂
  -- Show that C (n-1) is empty
  have hCn1_empty : (C (n-1)).card = 0 := by
    have h₁ : ∀ (c : Finset ℕ), c ∈ C (n-1) → False := by
      intro c hc
      have h₂ : c ∈ ((Icc 1 ((n-1)+1)).powerset.filter (fun c => c.card = k ∧ G c ∧ c.sum id < (n-1) ∧ (∀ z ∈ c, z + c.sum id < (n-1)) ∧ (∀ A ∈ c.powerset, ∀ B ∈ c.powerset, A.sum id + B.sum id ≠ (n-1)) ∧ (n-1) ≤ 2 * c.sum id)) := hc
      have h₃ : c.card = k := h₂.1.1.1.1.1.1
      have h₄ : G c := h₂.1.1.1.1.1.2
      have h₅ : c.sum id < (n-1) := h₂.1.1.1.1.2.1
      have h₆ : ∀ z ∈ c, z + c.sum id < (n-1) := h₂.1.1.1.1.2.2
      have h₇ : ∀ A ∈ c.powerset, ∀ B ∈ c.powerset, A.sum id + B.sum id ≠ (n-1) := h₂.1.1.1.1.2.3
      have h₈ : (n-1) ≤ 2 * c.sum id := h₂.1.1.1.1.2.4
      have h₉ : c ⊆ Icc 1 ((n-1)+1) := h₂.1.1.1.1.1.1
      -- Derive contradiction
      have h₁₀ : c.sum id < (n-1) := h₅
      have h₁₁ : (n-1) ≤ 2 * c.sum id := h₈
      have h₁₂ : c.sum id > 0 := by
        by_contra h
        have h₁₃ : c.sum id = 0 := by omega
        have h₁₄ : (n-1) ≤ 0 := by linarith
        have h₁₅ : n ≤ 1 := by omega
        have h₁₆ : 2 ^ (k + 1) + 4 ≤ n := hn4
        have h₁₇ : 2 ^ (k + 1) + 4 ≥ 2 ^ (0 + 1) + 4 := by
          apply Nat.pow_le_pow_right (by norm_num)
          <;> omega
        have h₁₈ : 2 ^ (0 + 1) + 4 = 6 := by norm_num
        linarith
      -- Use the bound on n to get a contradiction
      have h₁₃ : n < 512 * (k + 1) * 3^(k+1) := hn_bound
      have h₁₄ : (n-1) < n := by omega
      have h₁₅ : c.sum id < n := by omega
      have h₁₆ : n ≤ 2 * c.sum id := by
        omega
      -- This is similar to the previous case, but we need to be careful with n-1
      have h₁₇ : c.sum id > 0 := h₁₂
      have h₁₈ : ∑ z ∈ c, z ^ 2 ≤ (c.sum id) ^ 2 := by
        have h₁₉ : ∀ z ∈ c, z ≤ c.sum id := by
          intro z hz
          have h₂₀ : z ≤ c.sum id := by
            have h₂₁ : z ∈ c := hz
            have h₂₂ : z ≤ c.sum id := by
              calc
                z ≤ ∑ z ∈ c, z := by
                  apply Finset.single_le_sum (by simp [hz]) (by intro z hz _; simp_all [Finset.mem_Ico])
                _ = c.sum id := by simp [Finset.sum_id]
            exact h₂₂
          exact h₂₂
        calc
          ∑ z ∈ c, z ^ 2 ≤ ∑ z ∈ c, (c.sum id) ^ 2 := by
            apply Finset.sum_le_sum
            intro z hz
            have h₂₃ : z ≤ c.sum id := h₁₉ z hz
            have h₂₄ : 0 ≤ z := by positivity
            have h₂₅ : 0 ≤ c.sum id := by positivity
            nlinarith
          _ = (c.card) * (c.sum id) ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (c.sum id) ^ 2 := by
            have h₂₆ : c.card = k := h₃
            have h₂₇ : 2 ≤ k := hk
            have h₂₈ : c.card ≥ 2 := by omega
            have h₂₉ : c.sum id > 0 := h₁₂
            have h₃₀ : (c.card : ℕ) ≥ 1 := by omega
            nlinarith
      -- Use the bound on n to get a contradiction
      have h₁₉ : n < 512 * (k + 1) * 3^(k+1) := hn_bound
      have h₂₀ : (2^(k+1)+1)*(2^(k+1)+2) > 2^(2*(k+1)) := by
        have h₂₁ : (2^(k+1)+1)*(2^(k+1)+2) = 2^(2*(k+1)) + 3 * 2^(k+1) + 2 := by
          ring_nf
          <;> simp [pow_add, pow_mul, pow_one, mul_one]
          <;> ring_nf
        rw [h₂₁]
        nlinarith [pow_pos (by norm_num : 0 < 2) (k+1)]
      have h₂₁ : 2^(2*(k+1)) > 6 * (512 * (k + 1) * 3^(k+1))^2 := by
        have h₂₂ : 2 ≤ k := hk
        have h₂₃ : 2^(2*(k+1)) ≥ 2^(2*(2+1)) := by
          apply Nat.pow_le_pow_right (by norm_num)
          <;> omega
        have h₂₄ : 2^(2*(2+1)) = 2^6 := by norm_num
        have h₂₅ : 2^6 = 64 := by norm_num
        have h₂₆ : 6 * (512 * (k + 1) * 3^(k+1))^2 ≥ 6 * (512 * 3 * 3^3)^2 := by
          have h₂₇ : k ≥ 2 := hk
          have h₂₈ : k + 1 ≥ 3 := by omega
          have h₂₉ : 3^(k+1) ≥ 3^3 := by
            apply Nat.pow_le_pow_right (by norm_num)
            <;> omega
          have h₃₀ : 512 * (k + 1) * 3^(k+1) ≥ 512 * 3 * 3^3 := by
            nlinarith
          nlinarith
        have h₃₁ : 6 * (512 * 3 * 3^3)^2 = 6 * (512 * 81)^2 := by norm_num
        have h₃₂ : 6 * (512 * 81)^2 = 6 * 41472^2 := by norm_num
        have h₃₃ : 6 * 41472^2 = 103219206144 := by norm_num
        have h₃₄ : 64 > 103219206144 := by norm_num
        linarith
      have h₂₂ : n < 512 * (k + 1) * 3^(k+1) := hn_bound
      have h₂₃ : n^2 < (512 * (k + 1) * 3^(k+1))^2 := by
        exact Nat.pow_lt_pow_of_lt_left (by positivity) h₂₂ 2
      have h₂₄ : 6 * n^2 < 6 * (512 * (k + 1) * 3^(k+1))^2 := by
        nlinarith
      have h₂₅ : 2^(2*(k+1)) ≤ (2^(k+1)+1)*(2^(k+1)+2) := by
        nlinarith [pow_pos (by norm_num : 0 < 2) (k+1)]
      have h₂₆ : 2^(2*(k+1)) ≤ 6 * n^2 := by
        nlinarith
      have h₂₇ : 2^(2*(k+1)) < 6 * (512 * (k + 1) * 3^(k+1))^2 := by linarith
      have h₂₈ : 2^(2*(k+1)) > 6 * (512 * (k + 1) * 3^(k+1))^2 := h₂₁
      linarith
    have h₂ : (C (n-1)).card = 0 := by
      by_contra h
      have h₃ : 0 < (C (n-1)).card := by omega
