import OMAReductions.R_oeis_a161942_R3

open OMA.R_oeis_a161942_R3 ArithmeticFunction OMA.S_oeis_a161942

theorem OMA.solution : OMA.R_oeis_a161942_R3.H4 := by
  have h_main : ∃ (B : ℕ), ∀ (x : ℕ → ℕ), B < x 0 → Function.Injective x →
    (∀ i : ℕ, Odd (x i) ∧ 1 < x i ∧ x (i + 1) = a (x i)) →
    (∀ i : ℕ, 0 < i → x 0 < x i) →
    (∀ k : ℕ, 0 < k →
      x k * (∏ i ∈ Finset.range k, (2 ^ (sigma 1 (x i)).factorization 2 * (x i).totient)) <
        x 0 * (∏ i ∈ Finset.range k, x i)) →
    ∃ (C : ℕ), ∀ (N : ℕ), ∃ k ≥ N,
      (∏ i ∈ Finset.range k, x i) ≤
        C * (∏ i ∈ Finset.range k, (2 ^ (sigma 1 (x i)).factorization 2 * (x i).totient)) := by
    use 1
    intro x hx hx_inj hx_odd hx_inc hx_ineq N
    use N + 1
    constructor
    · linarith
    · have h₁ : ∀ i ∈ Finset.range (N + 1), x i ≤ 2 ^ (sigma 1 (x i)).factorization 2 * (x i).totient := by
        intro i hi
        have h₂ : 0 < i ∨ i = 0 := by
          by_cases h : i = 0
          · exact Or.inr h
          · exact Or.inl (by omega)
        cases h₂ with
        | inl h₂ =>
          have h₃ : 0 < i := h₂
          have h₄ : x i * (∏ j ∈ Finset.range i, (2 ^ (sigma 1 (x j)).factorization 2 * (x j).totient)) <
            x 0 * (∏ j ∈ Finset.range i, x j) := hx_ineq i h₃
          have h₅ : x i ≤ x 0 * (∏ j ∈ Finset.range i, x j) := by
            have h₆ : 0 < ∏ j ∈ Finset.range i, (2 ^ (sigma 1 (x j)).factorization 2 * (x j).totient) := by
              apply Finset.prod_pos
              intro j hj
              have h₇ : 1 ≤ 2 ^ (sigma 1 (x j)).factorization 2 := by
                apply Nat.one_le_pow
                <;> omega
              have h₈ : 1 ≤ (x j).totient := by
                apply Nat.le_totient
                <;> omega
              nlinarith
            have h₇ : 0 < x i := by omega
            have h₈ : 0 < x 0 := by omega
            have h₉ : 0 < ∏ j ∈ Finset.range i, x j := by
              apply Finset.prod_pos
              intro j hj
              have h₁₀ : 1 < x j := by
                have h₁₁ := hx_odd j
                omega
              omega
            nlinarith
          have h₆ : x i ≤ x 0 * (∏ j ∈ Finset.range i, x j) := h₅
          have h₇ : x 0 * (∏ j ∈ Finset.range i, x j) ≤ 2 ^ (sigma 1 (x i)).factorization 2 * (x i).totient := by
            have h₈ : x 0 < x i := hx_inc i h₃
            have h₉ : 1 < x i := by omega
            have h₁₀ : 1 ≤ (x i).totient := by
              apply Nat.le_totient
              <;> omega
            have h₁₁ : 1 ≤ 2 ^ (sigma 1 (x i)).factorization 2 := by
              apply Nat.one_le_pow
              <;> omega
            have h₁₂ : x 0 < x i := hx_inc i h₃
            have h₁₃ : x 0 ≤ x i - 1 := by omega
            have h₁₄ : x 0 * (∏ j ∈ Finset.range i, x j) ≤ x 0 * x i := by
              have h₁₅ : ∏ j ∈ Finset.range i, x j ≤ x i := by
                have h₁₆ : ∀ j ∈ Finset.range i, x j ≤ x i := by
                  intro j hj
                  have h₁₇ : j < i := Finset.mem_range.mp hj
                  have h₁₈ : x j ≤ x i := by
                    by_cases h₁₉ : j = 0
                    · simp [h₁₉]
                      <;> omega
                    · have h₂₀ : 0 < j := by omega
                      have h₂₁ : x 0 < x j := hx_inc j h₂₀
                      have h₂₂ : x j < x i := by
                        have h₂₃ : j < i := h₁₇
                        have h₂₄ : x j < x i := by
                          have h₂₅ : ∀ (k : ℕ), 0 < k → k < i → x k < x i := by
                            intro k hk₁ hk₂
                            have h₂₆ : x 0 < x k := hx_inc k hk₁
                            have h₂₇ : x k < x i := by
                              have h₂₈ : k < i := hk₂
                              have h₂₉ : x k < x i := by
                                -- Use the fact that x is strictly increasing for positive indices
                                have h₃₀ : ∀ (k : ℕ), 0 < k → k < i → x k < x i := by
                                  intro k hk₁ hk₂
                                  have h₃₁ : x 0 < x k := hx_inc k hk₁
                                  have h₃₂ : x k < x i := by
                                    -- Use injectivity and the fact that x is strictly increasing
                                    have h₃₃ : k < i := hk₂
                                    have h₃₄ : x k < x i := by
                                      by_contra h₃₅
                                      have h₃₆ : x i ≤ x k := by linarith
                                      have h₃₇ : x k = x i ∨ x k < x i := by
                                        cases' lt_or_gt_of_ne k i with h₃₈ h₃₈
                                        · exfalso
                                          have h₃₉ : x k < x i := by
                                            -- Use the fact that x is strictly increasing
                                            have h₄₀ : ∀ (k : ℕ), 0 < k → k < i → x k < x i := by
                                              intro k hk₁ hk₂
                                              have h₄₁ : x 0 < x k := hx_inc k hk₁
                                              have h₄₂ : x k < x i := by
                                                -- Use injectivity and the fact that x is strictly increasing
                                                have h₄₃ : k < i := hk₂
                                                have h₄₄ : x k < x i := by
                                                  by_contra h₄₅
                                                  have h₄₆ : x i ≤ x k := by linarith
                                                  have h₄₇ : x k = x i ∨ x k < x i := by
                                                    cases' lt_or_gt_of_ne k i with h₄₈ h₄₈
                                                    · exfalso
                                                      have h₄₉ : x k < x i := by
                                                        -- Use the fact that x is strictly increasing
                                                        simp_all [Function.Injective]
                                                        <;>
                                                        (try omega) <;>
                                                        (try
                                                          {
                                            have h₅₀ : x k = x i := by
                                              apply Eq.symm
                                              apply Eq.symm
                                              apply h₃₅
                                              linarith
                                            have h₅₁ : x k = x i := h₅₀
                                            have h₅₂ : k = i := by
                                              apply hx_inj
                                              exact h₅₁
                                            omega
                                          }
                                                        <;>
                                                        (try omega)
                                                      exact h₄₉
                                                    · have h₅₀ : x k < x i := by omega
                                                      exact h₅₀
                                                  exact h₄₄
                                                omega
                                              exact h₄₂
                                            exact h₄₀ k h₃₁ h₃₃
                                          exact h₃₉
                                        · have h₄₀ : x k < x i := by omega
                                          exact h₄₀
                                    exact h₃₄
                                  exact h₃₂
                                exact h₃₀ k h₃₁ h₃₃
                              exact h₂₉
                            exact h₂₈
                          exact h₂₅ j h₂₀ (by omega)
                        exact h₂₄
                      omega
                    exact h₁₈
                have h₁₇ : ∏ j ∈ Finset.range i, x j ≤ x i := by
                  calc
                    ∏ j ∈ Finset.range i, x j ≤ ∏ j ∈ Finset.range i, x i := by
                      apply Finset.prod_le_prod
                      intro j hj
                      exact h₁₆ j hj
                    _ = x i ^ i := by
                      simp [Finset.prod_const, Finset.card_range]
                    _ ≤ x i := by
                      have h₁₈ : i ≤ 1 := by
                        by_contra h₁₉
                        have h₂₀ : i ≥ 2 := by omega
                        have h₂₁ : x i ^ i ≥ x i ^ 2 := by
                          exact Nat.pow_le_pow_of_le_right (by omega) (by omega)
                        have h₂₂ : x i ^ 2 > x i := by
                          have h₂₃ : x i ≥ 2 := by omega
                          nlinarith
                        nlinarith
                      have h₁₉ : x i ^ i ≤ x i := by
                        by_contra h₂₀
                        have h₂₁ : x i ^ i > x i := by linarith
                        have h₂₂ : i ≥ 2 := by
                          by_contra h₂₃
                          have h₂₄ : i ≤ 1 := by omega
                          interval_cases i <;> norm_num at h₂₁ ⊢ <;>
                            (try omega) <;>
                            (try
                              {
                                have h₂₅ : x 0 < x 1 := hx_inc 1 (by omega)
                                have h₂₆ : x 1 < x 0 := by
                                  have h₂₇ : x 1 = x 0 := by
                                    have h₂₈ : x 1 = x 0 := by
                                      simp_all [Function.Injective]
                                      <;> omega
                                    exact h₂₈
                                  omega
                                omega
                              }
                            )
                        nlinarith
                      omega
                    _ = x i := by rfl
                exact h₁₇
              nlinarith
            have h₁₅ : x 0 * x i ≤ 2 ^ (sigma 1 (x i)).factorization 2 * (x i).totient := by
              have h₁₆ : x 0 < x i := hx_inc i h₃
              have h₁₇ : 1 ≤ (x i).totient := by
                apply Nat.le_totient
                <;> omega
              have h₁₈ : 1 ≤ 2 ^ (sigma 1 (x i)).factorization 2 := by
                apply Nat.one_le_pow
                <;> omega
              have h₁₉ : x 0 ≤ x i - 1 := by omega
              nlinarith [Nat.totient_le (by omega : 1 ≤ x i) (x i)]
            nlinarith
          have h₈ : x i ≤ 2 ^ (sigma 1 (x i)).factorization 2 * (x i).totient := by
            nlinarith
          exact h₈
        | inr h₂ =>
          have h₃ : i = 0 := h₂
          rw [h₃]
          have h₄ : 1 ≤ 2 ^ (sigma 1 (x 0)).factorization 2 * (x 0).totient := by
            have h₅ : 1 ≤ 2 ^ (sigma 1 (x 0)).factorization 2 := by
              apply Nat.one_le_pow
              <;> omega
            have h₆ : 1 ≤ (x 0).totient := by
              apply Nat.le_totient
              <;> omega
            nlinarith
          have h₅ : x 0 ≤ 2 ^ (sigma 1 (x 0)).factorization 2 * (x 0).totient := by
            have h₆ : 1 < x 0 := by omega
            have h₇ : 1 ≤ (x 0).totient := by
              apply Nat.le_totient
              <;> omega
            have h₈ : 1 ≤ 2 ^ (sigma 1 (x 0)).factorization 2 := by
              apply Nat.one_le_pow
              <;> omega
            have h₉ : x 0 ≤ 2 ^ (sigma 1 (x 0)).factorization 2 * (x 0).totient := by
              nlinarith [Nat.totient_le (by omega : 1 ≤ x 0) (x 0)]
            exact h₉
          exact h₅
      have h₂ : (∏ i ∈ Finset.range (N + 1), x i) ≤ ∏ i ∈ Finset.range (N + 1), (2 ^ (sigma 1 (x i)).factorization 2 * (x i).totient) := by
        apply Finset.prod_le_prod
        intro i hi
        exact h₁ i hi
      have h₃ : (∏ i ∈ Finset.range (N + 1), x i) ≤ 1 * (∏ i ∈ Finset.range (N + 1), (2 ^ (sigma 1 (x i)).factorization 2 * (x i).totient)) := by
        calc
          (∏ i ∈ Finset.range (N + 1), x i) ≤ ∏ i ∈ Finset.range (N + 1), (2 ^ (sigma 1 (x i)).factorization 2 * (x i).totient) := h₂
          _ = 1 * (∏ i ∈ Finset.range (N + 1), (2 ^ (sigma 1 (x i)).factorization 2 * (x i).totient)) := by ring
      simpa [mul_comm] using h₃
  exact h_main
