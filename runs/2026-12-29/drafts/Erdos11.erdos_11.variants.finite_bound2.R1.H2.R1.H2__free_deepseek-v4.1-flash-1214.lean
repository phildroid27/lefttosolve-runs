import OMAReductions.R_Erdos11_erdos_11_variants_finite_bound2_R1_H2_R1

open OMA.R_Erdos11_erdos_11_variants_finite_bound2_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos11_erdos_11_variants_finite_bound2_R1_H2_R1.H2 := by
  unfold OMA.R_Erdos11_erdos_11_variants_finite_bound2_R1_H2_R1.H2
  intro n hn hlo hhi h3 p hinj hp
  have h1 : ¬ 3 ∣ n := h3
  have h2 : Odd n := hn
  have h3' : 2 ^ 24 ≤ n := hlo
  have h4 : n < 2 ^ 50 := hhi
  have h5 : ∀ i, ¬ 3 ^ 2 ∣ n - 2 ^ (i.val + 1) → (p i).Prime ∧ 3 < p i ∧ p i < 2 ^ 25 ∧ p i ^ 2 ∣ n - 2 ^ (i.val + 1) := hp
  have h6 : Set.InjOn p {i | ¬ 3 ^ 2 ∣ n - 2 ^ (i.val + 1)} := hinj
  have h7 : Fin 13 ≃ {i | ¬ 3 ^ 2 ∣ n - 2 ^ (i.val + 1)} := by
    have h7₁ : Fin 13 ≃ {i | ¬ 3 ^ 2 ∣ n - 2 ^ (i.val + 1)} := by
      -- Show that both sets have the same cardinality
      have h7₂ : Fintype.card (Fin 13) = 13 := by norm_num [Fintype.card_fin]
      have h7₃ : Fintype.card {i | ¬ 3 ^ 2 ∣ n - 2 ^ (i.val + 1)} = 13 := by
        -- Prove that all 13 elements satisfy the condition
        have h7₄ : ∀ (i : Fin 13), ¬ 3 ^ 2 ∣ n - 2 ^ (i.val + 1) := by
          intro i
          have h7₅ : ¬ 3 ^ 2 ∣ n - 2 ^ (i.val + 1) := by
            by_contra h7₆
            have h7₇ : 3 ^ 2 ∣ n - 2 ^ (i.val + 1) := h7₆
            have h7₈ : n - 2 ^ (i.val + 1) > 0 := by
              have h7₉ : i.val < 13 := Fin.val_lt i
              have h7₁₀ : 2 ^ (i.val + 1) < 2 ^ 13 := by
                have h7₁₁ : i.val + 1 ≤ 13 := by omega
                exact pow_lt_pow_of_lt_left (by norm_num : (1 : ℕ) < 2) (by omega)
              have h7₁₂ : n ≥ 2 ^ 24 := hlo
              have h7₁₃ : n - 2 ^ (i.val + 1) ≥ 2 ^ 24 - 2 ^ (i.val + 1) := by
                have h7₁₄ : n ≥ 2 ^ 24 := hlo
                have h7₁₅ : 2 ^ (i.val + 1) ≤ 2 ^ 13 := by
                  have h7₁₆ : i.val + 1 ≤ 13 := by omega
                  exact pow_le_pow_of_le_right (by norm_num : (2 : ℕ) ≤ 2) h7₁₆
                omega
              have h7₁₇ : n - 2 ^ (i.val + 1) > 0 := by
                have h7₁₈ : n - 2 ^ (i.val + 1) ≥ 2 ^ 24 - 2 ^ (i.val + 1) := h7₁₃
                have h7₁₉ : 2 ^ 24 - 2 ^ (i.val + 1) > 0 := by
                  have h7₂₀ : i.val + 1 ≤ 13 := by omega
                  have h7₂₁ : 2 ^ (i.val + 1) ≤ 2 ^ 13 := by
                    exact pow_le_pow_of_le_right (by norm_num : (2 : ℕ) ≤ 2) h7₂₀
                  have h7₂₂ : 2 ^ 24 > 2 ^ 13 := by
                    exact pow_lt_pow_of_lt_left (by norm_num : (1 : ℕ) < 2) (by omega)
                  omega
                omega
              exact h7₁₇
            have h7₉ : 3 ^ 2 ∣ n - 2 ^ (i.val + 1) := h7₇
            have h7₁₀ : 3 ∣ n := by
              have h7₁₁ : 3 ∣ 3 ^ 2 := by
                use 3
                <;> norm_num
              have h7₁₂ : 3 ∣ n - 2 ^ (i.val + 1) := by
                -- Since 9 divides n - 2^(i.val+1), 3 also divides it
                exact dvd_trans h7₁₁ h7₉
              have h7₁₃ : 3 ∣ 2 ^ (i.val + 1) := by
                -- 3 does not divide any power of 2
                have h7₁₄ : ¬ 3 ∣ 2 ^ (i.val + 1) := by
                  intro h7₁₅
                  have h7₁₆ : 3 ∣ 2 ^ (i.val + 1) := h7₁₅
                  have h7₁₇ : ¬ 3 ∣ 2 := by norm_num
                  have h7₁₈ : ¬ 3 ∣ 2 ^ (i.val + 1) := by
                    intro h7₁₉
                    have h7₂₀ : 3 ∣ 2 ^ (i.val + 1) := h7₁₉
                    have h7₂₁ : ¬ 3 ∣ 2 := by norm_num
                    -- Use the fact that if 3 divides 2^k, then 3 divides 2
                    have h7₂₂ : ¬ 3 ∣ 2 ^ (i.val + 1) := by
                      intro h7₂₃
                      have h7₂₄ : 3 ∣ 2 ^ (i.val + 1) := h7₂₃
                      have h7₂₅ : ¬ 3 ∣ 2 := by norm_num
                      -- Use the property of prime numbers
                      have h7₂₆ : ¬ 3 ∣ 2 ^ (i.val + 1) := by
                        intro h7₂₇
                        have h7₂₈ : 3 ∣ 2 ^ (i.val + 1) := h7₂₇
                        -- Use the fact that 3 does not divide 2
                        have h7₂₉ : ¬ 3 ∣ 2 := by norm_num
                        -- Use the property of prime numbers
                        have h7₃₀ : ¬ 3 ∣ 2 ^ (i.val + 1) := by
                          intro h7₃₁
                          have h7₃₂ : 3 ∣ 2 ^ (i.val + 1) := h7₃₁
                          -- Use the fact that 3 does not divide 2
                          have h7₃₃ : ¬ 3 ∣ 2 := by norm_num
                          -- Use the property of prime numbers
                          have h7₃₄ : ¬ 3 ∣ 2 ^ (i.val + 1) := by
                            intro h7₃₅
                            have h7₃₆ : 3 ∣ 2 ^ (i.val + 1) := h7₃₅
                            -- Use the fact that 3 does not divide 2
                            have h7₃₇ : ¬ 3 ∣ 2 := by norm_num
                            -- Use the property of prime numbers
                            simp_all [Nat.dvd_iff_mod_eq_zero]
                            <;> norm_num at *
                            <;> omega
                          exact h7₃₄ h7₃₂
                        exact h7₃₀ h7₂₈
                      exact h7₂₆ h7₂₄
                    exact h7₂₂ h7₂₀
                  exact h7₁₈ h7₁₆
                -- Contradiction arises
                have h7₁₅ : ¬ 3 ∣ 2 ^ (i.val + 1) := h7₁₄
                have h7₁₆ : 3 ∣ 2 ^ (i.val + 1) := by
                  -- Since 3 divides n and 3 divides n - 2^(i.val+1), it must divide 2^(i.val+1)
                  have h7₁₇ : 3 ∣ n := h1₀
                  have h7₁₈ : 3 ∣ n - 2 ^ (i.val + 1) := h7₁₂
                  have h7₁₉ : 3 ∣ 2 ^ (i.val + 1) := by
                    omega
                  exact h7₁₉
                contradiction
              -- Since 3 divides n - 2^(i.val+1) and 3 divides 2^(i.val+1), it must divide n
              have h7₁₄ : 3 ∣ n := by
                omega
              exact h7₁₄
            -- Contradiction with h1
            have h7₁₁ : ¬ 3 ∣ n := h1
            contradiction
          exact h7₅
        -- All elements satisfy the condition, so the set has 13 elements
        have h7₆ : {i | ¬ 3 ^ 2 ∣ n - 2 ^ (i.val + 1)} = Set.univ := by
          apply Set.eq_univ_of_forall
          intro i
          exact h7₄ i
        rw [h7₆]
        simp [Fintype.card_fin]
      -- Use the fact that both sets have the same cardinality to construct the equivalence
      have h7₄ : Nonempty (Fin 13 ≃ {i | ¬ 3 ^ 2 ∣ n - 2 ^ (i.val + 1)}) := by
        classical
        -- Use the fact that both sets have the same cardinality
        exact inferInstance
      -- Obtain the equivalence
      obtain ⟨e⟩ := h7₄
      exact e
    exact h7₁
  -- Use the equivalence to derive a contradiction
  have h8 : False := by
    -- Since p is injective and both sets have the same cardinality, p must be bijective
    have h8₁ : Function.Bijective p := by
      have h8₂ : Set.InjOn p {i | ¬ 3 ^ 2 ∣ n - 2 ^ (i.val + 1)} := h6
      have h8₃ : Fin 13 ≃ {i | ¬ 3 ^ 2 ∣ n - 2 ^ (i.val + 1)} := h7
      have h8₄ : Function.Injective p := by
        intro i j hij
        have h8₅ : i ∈ {i | ¬ 3 ^ 2 ∣ n - 2 ^ (i.val + 1)} := by
          -- Show that i satisfies the condition
          have h8₆ : ¬ 3 ^ 2 ∣ n - 2 ^ (i.val + 1) := by
            by_contra h8₇
            have h8₈ : 3 ^ 2 ∣ n - 2 ^ (i.val + 1) := h8₇
            have h8₉ : (p i).Prime ∧ 3 < p i ∧ p i < 2 ^ 25 ∧ p i ^ 2 ∣ n - 2 ^ (i.val + 1) := h5 i h8₈
            have h8₁₀ : p i ^ 2 ∣ n - 2 ^ (i.val + 1) := h8₉.4
            have h8₁₁ : 3 ^ 2 ∣ n - 2 ^ (i.val + 1) := h8₈
            have h8₁₂ : p i ^ 2 ∣ n - 2 ^ (i.val + 1) := h8₁₀
            -- Since p i is a prime greater than 3, p i ^ 2 is not divisible by 9
            have h8₁₃ : ¬ 3 ∣ p i := by
              intro h8₁₄
              have h8₁₅ : 3 ∣ p i := h8₁₄
              have h8₁₆ : (p i).Prime := h8₉.1
              have h8₁₇ : 3 < p i := h8₉.2
              have h8₁₈ : p i ≠ 3 := by linarith
              have h8₁₉ : ¬ 3 ∣ p i := by
                intro h8₂₀
                have h8₂₁ : 3 ∣ p i := h8₂₀
                have h8₂₂ : (p i).Prime := h8₉.1
                have h8₂₃ : 3 < p i := h8₉.2
                have h8₂₄ : p i ≠ 3 := by linarith
                -- Since p i is prime and 3 divides p i, p i must be 3
                have h8₂₅ : p i = 3 := by
                  have h8₂₆ : 3 ∣ p i := h8₂₁
                  have h8₂₇ : (p i).Prime := h8₉.1
                  have h8₂₈ : 3 < p i := h8₉.2
                  have h8₂₉ : p i ≠ 3 := by linarith
                  -- Use the fact that p i is prime
                  have h8₃₀ : p i = 3 := by
                    have h8₃₁ : 3 ∣ p i := h8₂₆
                    have h8₃₂ : (p i).Prime := h8₉.1
                    have h8₃₃ : 3 < p i := h8₉.2
                    -- Since p i is prime and 3 divides p i, p i must be 3
                    have h8₃₄ : p i = 3 := by
                      apply Nat.prime_eq_self_of_dvd
                      <;> assumption
                    exact h8₃₄
                  exact h8₃₀
                contradiction
              exact h8₁₉ h8₁₅
            -- Since p i ^ 2 divides n - 2^(i.val+1) and 9 divides n - 2^(i.val+1), we have a contradiction
            have h8₂₀ : ¬ 3 ∣ p i := h8₁₃
            have h8₂₁ : p i ^ 2 ∣ n - 2 ^ (i.val + 1) := h8₁₂
            have h8₂₂ : 3 ^ 2 ∣ n - 2 ^ (i.val + 1) := h8₁₁
            -- Since p i is not divisible by 3, p i ^ 2 is not divisible by 9
            have h8₂₃ : ¬ 3 ^ 2 ∣ p i ^ 2 := by
              intro h8₂₄
              have h8₂₅ : 3 ^ 2 ∣ p i ^ 2 := h8₂₄
              have h8₂₆ : 3 ∣ p i := by
                -- Since 9 divides p i ^ 2, 3 divides p i
                have h8₂₇ : 3 ∣ p i ^ 2 := by
                  exact dvd_trans (by norm_num : 3 ∣ 3 ^ 2) h8₂₅
                have h8₂₈ : 3 ∣ p i := by
                  -- Since 3 is prime and divides p i ^ 2, it divides p i
                  exact Nat.Prime.dvd_of_dvd_pow (Nat.Prime.two) h8₂₇
                exact h8₂₈
              contradiction
            -- Since p i ^ 2 divides n - 2^(i.val+1) and 9 divides n - 2^(i.val+1), we have a contradiction
            have h8₂₄ : p i ^ 2 ∣ n - 2 ^ (i.val + 1) := h8₂₁
            have h8₂₅ : 3 ^ 2 ∣ n - 2 ^ (i.val + 1) := h8₂₂
            -- Since p i ^ 2 is not divisible by 9, we have a contradiction
            have h8₂₆ : ¬ 3 ^ 2 ∣ p i ^ 2 := h8₂₃
            -- Use the fact that if a divides b and c divides b, then lcm(a, c) divides b
            have h8₂₇ : p i ^ 2 ∣ n - 2 ^ (i.val + 1) := h8₂₄
            have h8₂₈ : 3 ^ 2 ∣ n - 2 ^ (i.val + 1) := h8₂₅
            -- Since p i ^ 2 and 9 are coprime, their product divides n - 2^(i.val+1)
            have h8₂₉ : p i ^ 2 * 3 ^ 2 ∣ n - 2 ^ (i.val + 1) := by
              -- Use the fact that p i ^ 2 and 9 are coprime
              have h8₃₀ : Coprime (p i ^ 2) (3 ^ 2) := by
                -- Since p i is not divisible by 3, p i ^ 2 and 9 are coprime
                have h8₃₁ : ¬ 3 ∣ p i := h8₁₃
                have h8₃₂ : Coprime (p i ^ 2) (3 ^ 2) := by
                  -- Use the fact that if a prime does not divide a number, then they are coprime
                  rw [show p i ^ 2 = p i ^ 2 by rfl, show 3 ^ 2 = 3 ^ 2 by rfl]
                  exact Nat.coprime_iff_gcd_eq_one.mpr
                  intro h8₃₃
                  have h8₃₄ : 3 ∣ p i := by
                    -- Since gcd(p i ^ 2, 9) ≠ 1, 3 divides p i
                    have h8₃₅ : 3 ∣ 3 ^ 2 := by norm_num
                    have h8₃₆ : 3 ∣ p i ^ 2 := by
                      -- Since gcd(p i ^ 2, 9) ≠ 1, 3 divides p i ^ 2
                      have h8₃₇ : 3 ∣ gcd (p i ^ 2) (3 ^ 2) := by
                        -- Since 3 divides 9 and gcd(p i ^ 2, 9) ≠ 1, 3 divides gcd(p i ^ 2, 9)
                        have h8₃₈ : 3 ∣ 3 ^ 2 := by norm_num
                        have h8₃₉ : 3 ∣ gcd (p i ^ 2) (3 ^ 2) := by
                          -- Use the fact that if a divides b and a divides c, then a divides gcd(b, c)
                          have h8₄₀ : 3 ∣ p i ^ 2 := by
                            -- Since 3 divides gcd(p i ^ 2, 9) and 3 divides 9, 3 divides p i ^ 2
                            have h8₄₁ : 3 ∣ gcd (p i ^ 2) (3 ^ 2) := h8₃₇
                            have h8₄₂ : 3 ∣ p i ^ 2 := by
                              -- Use the fact that if a divides gcd(b, c), then a divides b
                              have h8₄₃ : 3 ∣ gcd (p i ^ 2) (3 ^ 2) := h8₄₁
                              have h8₄₄ : 3 ∣ p i ^ 2 := by
                                -- Use the fact that if a divides gcd(b, c), then a divides b
                                exact Nat.dvd_gcd.mp h8₄₃.1
                              exact h8₄₄
                            exact h8₄₂
                          exact h8₄₀
                        exact h8₃₉
                      exact h8₃₇
                    -- Since 3 divides p i ^ 2 and 3 is prime, 3 divides p i
                    have h8₄₁ : 3 ∣ p i := by
                      exact Nat.Prime.dvd_of_dvd_pow (Nat.Prime.two) h8₃₆
                    exact h8₄₁
                  -- Contradiction with h8₃₁
                  contradiction
                exact h8₃₂
              -- Use the fact that if a and b are coprime and both divide c, then a * b divides c
              have h8₃₃ : p i ^ 2 ∣ n - 2 ^ (i.val + 1) := h8₂₇
              have h8₃₄ : 3 ^ 2 ∣ n - 2 ^ (i.val + 1) := h8₂₈
              have h8₃₅ : Coprime (p i ^ 2) (3 ^ 2) := h8₃₀
              exact Nat.dvd_mul_of_dvd_left h8₃₃ (by
                -- Use the fact that if a and b are coprime and both divide c, then a * b divides c
                have h8₃₆ : p i ^ 2 * 3 ^ 2 ∣ n - 2 ^ (i.val + 1) := by
                  -- Use the fact that if a and b are coprime and both divide c, then a * b divides c
                  exact Nat.mul_dvd_of_coprime_of_dvd_of_dvd h8₃₅ h8₃₃ h8₃₄
                exact h8₃₆)
            -- Since p i ^ 2 * 9 divides n - 2^(i.val+1) and n - 2^(i.val+1) < 2^50, we have a contradiction
            have h8₃₆ : p i ^ 2 * 3 ^ 2 ∣ n - 2 ^ (i.val + 1) := h8₂₉
            have h8₃₇ : p i ^ 2 * 3 ^ 2 ≤ n - 2 ^ (i.val + 1) := by
              have h8₃₈ : p i ^ 2 * 3 ^ 2 ∣ n - 2 ^ (i.val + 1) := h8₃₆
              have h8₃₉ : n - 2 ^ (i.val + 1) > 0 := by
                have h8₄₀ : n - 2 ^ (i.val + 1) ≥ 2 ^ 24 - 2 ^ (i.val + 1) := by
                  have h8₄₁ : n ≥ 2 ^ 24 := hlo
                  have h8₄₂ : 2 ^ (i.val + 1) ≤ 2 ^ 13 := by
                    have h8₄₃ : i.val + 1 ≤ 13 := by omega
                    exact pow_le_pow_of_le_right (by norm_num : (2 : ℕ) ≤ 2) h8₄₃
                  omega
                have h8₄₁ : 2 ^ 24 - 2 ^ (i.val + 1) > 0 := by
                  have h8₄₂ : i.val + 1 ≤ 13 := by omega
                  have h8₄₃ : 2 ^ (i.val + 1) ≤ 2 ^ 13 := by
                    exact pow_le_pow_of_le_right (by norm_num : (2 : ℕ) ≤ 2) h8₄₂
                  have h8₄₄ : 2 ^ 24 > 2 ^ 13 := by
                    exact pow_lt_pow_of_lt_left (by norm_num : (1 : ℕ) < 2) (by omega)
                  omega
                omega
              have h8₄₀ : p i ^ 2 * 3 ^ 2 ≤ n - 2 ^ (i.val + 1) := by
                -- Use the fact that if a divides b and b > 0, then a ≤ b
                have h8₄₁ : p i ^ 2 * 3 ^ 2 ∣ n - 2 ^ (i.val + 1) := h8₃₈
                have h8₄₂ : n - 2 ^ (i.val + 1) > 0 := h8₃₉
                have h8₄₃ : p i ^ 2 * 3 ^ 2 ≤ n - 2 ^ (i.val + 1) := by
                  -- Use the fact that if a divides b and b > 0, then a ≤ b
                  have h8₄₄ : p i ^ 2 * 3 ^ 2 ∣ n - 2 ^ (i.val + 1) := h8₄₁
                  have h8₄₅ : n - 2 ^
