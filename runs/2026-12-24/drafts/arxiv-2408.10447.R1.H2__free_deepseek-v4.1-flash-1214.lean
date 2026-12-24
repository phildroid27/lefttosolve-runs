import OMAReductions.R_arxiv_2408_10447_R1

theorem OMA.solution : OMA.R_arxiv_2408_10447_R1.H2 := by
  intro upper h₁ h₂ h₃ x h₄
  have h₅ : Real.log x ≥ 1 := by
    have h₅₁ : Real.log (Real.exp 1) = 1 := by norm_num [Real.log_exp]
    have h₅₂ : Real.log x ≥ Real.log (Real.exp 1) := by
      apply Real.log_le_log
      · linarith
      · linarith
    linarith
  
  have h₆ : Real.log x > 0 := by linarith
  
  have h₇ : 0 < x := by linarith
  
  have h₈ : 0 < upper := by linarith
  
  have h₉ : 0 < upper * Real.log x := by positivity
  
  have h₁₀ : (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ x := by
    have h₁₀₁ : (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ (⌊x⌋₊ : ℝ) := by
      have h₁₀₂ : ∀ (n : ℕ), (Nat.primeCounting n : ℝ) ≤ (n : ℝ) := by
        intro n
        have h₁₀₃ : (Nat.primeCounting n : ℝ) ≤ (n : ℝ) := by
          -- Prove that the number of primes up to n is at most n.
          have h₁₀₄ : Nat.primeCounting n ≤ n := by
            -- Use the fact that primeCounting n counts primes ≤ n, and there are at most n such numbers.
            have h₁₀₅ : Nat.primeCounting n ≤ n := by
              -- Use the property of primeCounting.
              have h₁₀₆ : Nat.primeCounting n ≤ n := by
                -- Use the fact that primeCounting n is the number of primes ≤ n.
                -- This is at most n because there are at most n numbers ≤ n.
                calc
                  Nat.primeCounting n ≤ n := by
                    -- Use the property of primeCounting.
                    have h₁₀₇ : Nat.primeCounting n ≤ n := by
                      -- Use the fact that primeCounting n counts primes ≤ n.
                      -- This is at most n because there are at most n numbers ≤ n.
                      exact Nat.primeCounting_le_self n
                    exact h₁₀₇
                  _ = n := by rfl
              exact h₁₀₆
            exact h₁₀₅
          exact_mod_cast h₁₀₄
        exact h₁₀₃
      have h₁₀₈ : (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ (⌊x⌋₊ : ℝ) := by
        have h₁₀₉ : (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ (⌊x⌋₊ : ℝ) := by
          have h₁₁₀ : (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ (⌊x⌋₊ : ℝ) := by
            -- Use the fact that primeCounting n ≤ n for any natural number n.
            have h₁₁₁ : (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ (⌊x⌋₊ : ℝ) := by
              -- Cast the natural number inequality to reals.
              have h₁₁₂ : Nat.primeCounting ⌊x⌋₊ ≤ ⌊x⌋₊ := by
                -- Use the general lemma.
                exact h₁₀₂ ⌊x⌋₊
              exact_mod_cast h₁₁₂
            exact h₁₁₁
          exact h₁₁₀
        exact h₁₀₉
      exact h₁₀₈
    have h₁₁₃ : (⌊x⌋₊ : ℝ) ≤ x := by
      -- Prove that the positive part of the floor of x is at most x.
      have h₁₁₄ : (⌊x⌋₊ : ℝ) ≤ x := by
        -- Use the property of the positive part of the floor.
        have h₁₁₅ : ⌊x⌋₊ ≤ x := by
          -- Use the fact that the positive part of the floor is at most x.
          have h₁₁₆ : ⌊x⌋₊ ≤ x := by
            -- Use the property of the positive part of the floor.
            cases' le_or_lt 0 x with h h
            · -- Case: 0 ≤ x
              have h₁₁₇ : ⌊x⌋₊ = ⌊x⌋ := by
                rw [Int.posOfNat_eq_nat_abs]
                <;> simp [h, Int.nat_abs_of_nonneg]
                <;> norm_cast
                <;> linarith
              rw [h₁₁₇]
              have h₁₁₈ : (⌊x⌋ : ℝ) ≤ x := by
                exact Int.floor_le x
              exact_mod_cast h₁₁₈
            · -- Case: x < 0
              have h₁₁₉ : ⌊x⌋₊ = 0 := by
                rw [Int.posOfNat_eq_nat_abs]
                <;> simp [h, Int.nat_abs_of_nonpos]
                <;> norm_cast
                <;> linarith
              rw [h₁₁₉]
              norm_num
              <;> linarith
          exact_mod_cast h₁₁₆
        exact h₁₁₅
      exact h₁₁₄
    calc
      (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ (⌊x⌋₊ : ℝ) := h₁₀₁
      _ ≤ x := h₁₁₃
  
  have h₁₁ : (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤
      x / Real.log x *
        (∑ j ∈ Finset.range ⌊upper * Real.log x⌋₊, (j.factorial : ℝ) / Real.log x ^ j) +
      (upper * Real.log x - (⌊upper * Real.log x⌋₊ : ℝ)) * x / Real.log x *
        (((⌊upper * Real.log x⌋₊).factorial : ℝ) / Real.log x ^ ⌊upper * Real.log x⌋₊) := by
    have h₁₁₁ : 0 < Real.log x := by linarith
    have h₁₁₂ : 0 < x / Real.log x := by positivity
    have h₁₁₃ : 0 < upper * Real.log x := by positivity
    have h₁₁₄ : 0 < Real.log x ^ ⌊upper * Real.log x⌋₊ := by positivity
    have h₁₁₅ : 0 < Real.log x ^ j := by
      intro j
      positivity
    -- Use the fact that the sum is non-negative and the second term is non-negative.
    have h₁₁₆ : 0 ≤ ∑ j ∈ Finset.range ⌊upper * Real.log x⌋₊, (j.factorial : ℝ) / Real.log x ^ j := by
      apply Finset.sum_nonneg
      intro j _
      positivity
    have h₁₁₇ : 0 ≤ (upper * Real.log x - (⌊upper * Real.log x⌋₊ : ℝ)) := by
      have h₁₁₈ : (⌊upper * Real.log x⌋₊ : ℝ) ≤ upper * Real.log x := by
        -- Prove that the positive part of the floor is at most the number.
        have h₁₁₉ : ⌊upper * Real.log x⌋₊ ≤ upper * Real.log x := by
          cases' le_or_lt 0 (upper * Real.log x) with h h
          · -- Case: 0 ≤ upper * Real.log x
            have h₁₂₀ : ⌊upper * Real.log x⌋₊ = ⌊upper * Real.log x⌋ := by
              rw [Int.posOfNat_eq_nat_abs]
              <;> simp [h, Int.nat_abs_of_nonneg]
              <;> norm_cast
              <;> linarith
            rw [h₁₂₀]
            have h₁₂₁ : (⌊upper * Real.log x⌋ : ℝ) ≤ upper * Real.log x := by
              exact Int.floor_le (upper * Real.log x)
            exact_mod_cast h₁₂₁
          · -- Case: upper * Real.log x < 0
            have h₁₂₂ : ⌊upper * Real.log x⌋₊ = 0 := by
              rw [Int.posOfNat_eq_nat_abs]
              <;> simp [h, Int.nat_abs_of_nonpos]
              <;> norm_cast
              <;> linarith
            rw [h₁₂₂]
            norm_num
            <;> linarith
        exact_mod_cast h₁₁₉
      linarith
    have h₁₁₈ : 0 ≤ x / Real.log x := by positivity
    have h₁₁₉ : 0 ≤ (((⌊upper * Real.log x⌋₊).factorial : ℝ) / Real.log x ^ ⌊upper * Real.log x⌋₊) := by positivity
    have h₁₂₀ : 0 ≤ (upper * Real.log x - (⌊upper * Real.log x⌋₊ : ℝ)) * x / Real.log x * (((⌊upper * Real.log x⌋₊).factorial : ℝ) / Real.log x ^ ⌊upper * Real.log x⌋₊) := by positivity
    have h₁₂₁ : 0 ≤ x / Real.log x * (∑ j ∈ Finset.range ⌊upper * Real.log x⌋₊, (j.factorial : ℝ) / Real.log x ^ j) := by positivity
    -- Use the fact that π(x) ≤ x and the right-hand side is at least x.
    have h₁₂₂ : x ≤ x / Real.log x *
        (∑ j ∈ Finset.range ⌊upper * Real.log x⌋₊, (j.factorial : ℝ) / Real.log x ^ j) +
      (upper * Real.log x - (⌊upper * Real.log x⌋₊ : ℝ)) * x / Real.log x *
        (((⌊upper * Real.log x⌋₊).factorial : ℝ) / Real.log x ^ ⌊upper * Real.log x⌋₊) := by
      -- Use the fact that the sum is at least 1 and the second term is non-negative.
      have h₁₂₃ : 1 ≤ ∑ j ∈ Finset.range ⌊upper * Real.log x⌋₊, (j.factorial : ℝ) / Real.log x ^ j := by
        -- Prove that the sum is at least 1.
        have h₁₂₄ : 0 < ⌊upper * Real.log x⌋₊ := by
          -- Prove that the floor is positive.
          have h₁₂₅ : 0 < upper * Real.log x := by positivity
          have h₁₂₆ : 0 < ⌊upper * Real.log x⌋₊ := by
            cases' le_or_lt 0 (upper * Real.log x) with h h
            · -- Case: 0 ≤ upper * Real.log x
              have h₁₂₇ : ⌊upper * Real.log x⌋₊ = ⌊upper * Real.log x⌋ := by
                rw [Int.posOfNat_eq_nat_abs]
                <;> simp [h, Int.nat_abs_of_nonneg]
                <;> norm_cast
                <;> linarith
              rw [h₁₂₇]
              have h₁₂₈ : 0 < ⌊upper * Real.log x⌋ := by
                -- Prove that the floor is positive.
                have h₁₂₉ : 1 ≤ upper * Real.log x := by
                  -- Prove that upper * Real.log x ≥ 1.
                  have h₁₃₀ : upper > 1 := by linarith
                  have h₁₃₁ : Real.log x ≥ 1 := by linarith
                  nlinarith [Real.log_pos (by linarith : (1 : ℝ) < x)]
                have h₁₃₂ : 0 < upper * Real.log x := by positivity
                have h₁₃₃ : 1 ≤ ⌊upper * Real.log x⌋ := by
                  -- Prove that the floor is at least 1.
                  have h₁₃₄ : 1 ≤ upper * Real.log x := by linarith
                  have h₁₃₅ : 1 ≤ ⌊upper * Real.log x⌋ := by
                    -- Use the property of the floor.
                    linarith [Int.floor_le (upper * Real.log x), Int.floor_int_cast_one (by norm_num : (1 : ℤ) ≤ ⌊upper * Real.log x⌋)]
                  linarith
                linarith
              linarith
            · -- Case: upper * Real.log x < 0
              exfalso
              linarith
          exact h₁₂₆
        -- Use the fact that the first term of the sum is 1.
        have h₁₃₁ : (∑ j ∈ Finset.range ⌊upper * Real.log x⌋₊, (j.factorial : ℝ) / Real.log x ^ j) ≥ 1 := by
          have h₁₃₂ : 0 ∈ Finset.range ⌊upper * Real.log x⌋₊ := by
            rw [Finset.mem_range]
            omega
          have h₁₃₃ : (∑ j ∈ Finset.range ⌊upper * Real.log x⌋₊, (j.factorial : ℝ) / Real.log x ^ j) ≥ (0.factorial : ℝ) / Real.log x ^ 0 := by
            apply Finset.sum_le_sum_of_nonneg_of_le
            · intro j _
              positivity
            · rw [show (0 : ℕ) = 0 by rfl]
              simp [h₁₃₂]
              <;>
              (try norm_num) <;>
              (try positivity) <;>
              (try linarith)
          have h₁₃₄ : (0.factorial : ℝ) / Real.log x ^ 0 = 1 := by
            norm_num [Real.log_pow]
          linarith
        linarith
      have h₁₃₅ : x / Real.log x * 1 ≤ x / Real.log x *
        (∑ j ∈ Finset.range ⌊upper * Real.log x⌋₊, (j.factorial : ℝ) / Real.log x ^ j) := by
        gcongr
      have h₁₃₆ : x / Real.log x * 1 = x / Real.log x := by ring
      have h₁₃₇ : x / Real.log x ≤ x / Real.log x *
        (∑ j ∈ Finset.range ⌊upper * Real.log x⌋₊, (j.factorial : ℝ) / Real.log x ^ j) := by
        linarith
      have h₁₃₈ : x ≤ x / Real.log x := by
        -- Prove that x ≤ x / Real.log x.
        have h₁₃₉ : Real.log x ≥ 1 := by linarith
        have h₁₄₀ : 0 < Real.log x := by linarith
        have h₁₄₁ : 0 < x := by linarith
        have h₁₄₂ : x / Real.log x ≥ x := by
          -- Use the fact that Real.log x ≥ 1.
          rw [ge_iff_le]
          rw [div_le_iff (by positivity)]
          nlinarith
        linarith
      have h₁₄₃ : x ≤ x / Real.log x *
        (∑ j ∈ Finset.range ⌊upper * Real.log x⌋₊, (j.factorial : ℝ) / Real.log x ^ j) := by
        linarith
      have h₁₄₄ : x ≤ x / Real.log x *
        (∑ j ∈ Finset.range ⌊upper * Real.log x⌋₊, (j.factorial : ℝ) / Real.log x ^ j) +
        (upper * Real.log x - (⌊upper * Real.log x⌋₊ : ℝ)) * x / Real.log x *
          (((⌊upper * Real.log x⌋₊).factorial : ℝ) / Real.log x ^ ⌊upper * Real.log x⌋₊) := by
        linarith
      linarith
    linarith
  
  exact h₁₁
