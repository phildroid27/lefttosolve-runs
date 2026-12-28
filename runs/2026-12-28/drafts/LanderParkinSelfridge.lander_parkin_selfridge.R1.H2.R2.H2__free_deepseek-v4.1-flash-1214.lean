import OMAReductions.R_LanderParkinSelfridge_lander_parkin_selfridge_R1_H2_R2

open OMA.R_LanderParkinSelfridge_lander_parkin_selfridge_R1_H2_R2 Finset Polynomial

theorem OMA.solution : OMA.R_LanderParkinSelfridge_lander_parkin_selfridge_R1_H2_R2.H2 := by
  intro k n D hk hn hnk hD x y hx hy hxy hx0v hxDv B hB hBdiv hdiv
  have h₁ : (∑ i : Fin n, (B + x i : ℤ) ^ k : ℤ) ≠ ∑ j : Fin n, (B + y j : ℤ) ^ k := by
    by_contra h
    have h₂ : (∑ i : Fin n, (B + x i : ℤ) ^ k : ℤ) = ∑ j : Fin n, (B + y j : ℤ) ^ k := by linarith
    -- Use the trailing coefficient condition to derive a contradiction
    have h₃ : (B : ℤ) ∣ ((∑ i : Fin n, (X + C (x i : ℤ)) ^ k : Polynomial ℤ) - ∑ j : Fin n, (X + C (y j : ℤ)) ^ k).trailingCoeff := hdiv
    -- Compute the trailing coefficient of the difference of polynomials
    have h₄ : ((∑ i : Fin n, (X + C (x i : ℤ)) ^ k : Polynomial ℤ) - ∑ j : Fin n, (X + C (y j : ℤ)) ^ k).trailingCoeff = 0 := by
      -- Show that the polynomial is zero by comparing coefficients
      have h₅ : (∑ i : Fin n, (X + C (x i : ℤ)) ^ k : Polynomial ℤ) = ∑ j : Fin n, (X + C (y j : ℤ)) ^ k := by
        -- Use the fact that the sums of powers are equal to show the polynomials are equal
        have h₆ : ∀ (m : ℕ), m ≤ k → (∑ i : Fin n, (x i : ℤ) ^ m) = ∑ j : Fin n, (y j : ℤ) ^ m := by
          intro m hm
          have h₇ : (∑ i : Fin n, (B + x i : ℤ) ^ k : ℤ) = ∑ j : Fin n, (B + y j : ℤ) ^ k := h₂
          -- Expand (B + x i)^k using the binomial theorem and compare coefficients
          have h₈ : ∑ i : Fin n, (B + x i : ℤ) ^ k = ∑ i : Fin n, ∑ l : Fin (k + 1), (k.choose l : ℤ) * B ^ l * (x i : ℤ) ^ (k - l) := by
            apply Finset.sum_congr rfl
            intro i _
            rw [show (B + x i : ℤ) ^ k = ∑ l : Fin (k + 1), (k.choose l : ℤ) * B ^ l * (x i : ℤ) ^ (k - l) by
              have h₉ : (B + x i : ℤ) ^ k = ∑ l : Fin (k + 1), (k.choose l : ℤ) * B ^ l * (x i : ℤ) ^ (k - l) := by
                calc
                  (B + x i : ℤ) ^ k = ∑ l : Fin (k + 1), (k.choose l : ℤ) * B ^ l * (x i : ℤ) ^ (k - l) := by
                    rw [add_pow]
                    apply Finset.sum_congr rfl
                    intro l _
                    simp [Fin.val_zero, Fin.val_succ, Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_pow, pow_add, pow_mul, mul_assoc]
                    <;> ring_nf
                    <;> simp [Fin.val_zero, Fin.val_succ, Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_pow]
                    <;> ring_nf
                  _ = ∑ l : Fin (k + 1), (k.choose l : ℤ) * B ^ l * (x i : ℤ) ^ (k - l) := by rfl
              exact h₉
            ]
          have h₉ : ∑ j : Fin n, (B + y j : ℤ) ^ k = ∑ j : Fin n, ∑ l : Fin (k + 1), (k.choose l : ℤ) * B ^ l * (y j : ℤ) ^ (k - l) := by
            apply Finset.sum_congr rfl
            intro j _
            rw [show (B + y j : ℤ) ^ k = ∑ l : Fin (k + 1), (k.choose l : ℤ) * B ^ l * (y j : ℤ) ^ (k - l) by
              have h₁₀ : (B + y j : ℤ) ^ k = ∑ l : Fin (k + 1), (k.choose l : ℤ) * B ^ l * (y j : ℤ) ^ (k - l) := by
                calc
                  (B + y j : ℤ) ^ k = ∑ l : Fin (k + 1), (k.choose l : ℤ) * B ^ l * (y j : ℤ) ^ (k - l) := by
                    rw [add_pow]
                    apply Finset.sum_congr rfl
                    intro l _
                    simp [Fin.val_zero, Fin.val_succ, Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_pow, pow_add, pow_mul, mul_assoc]
                    <;> ring_nf
                    <;> simp [Fin.val_zero, Fin.val_succ, Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_pow]
                    <;> ring_nf
                  _ = ∑ l : Fin (k + 1), (k.choose l : ℤ) * B ^ l * (y j : ℤ) ^ (k - l) := by rfl
              exact h₁₀
            ]
          have h₁₀ : ∑ i : Fin n, ∑ l : Fin (k + 1), (k.choose l : ℤ) * B ^ l * (x i : ℤ) ^ (k - l) = ∑ j : Fin n, ∑ l : Fin (k + 1), (k.choose l : ℤ) * B ^ l * (y j : ℤ) ^ (k - l) := by
            linarith
          -- Compare coefficients of B^m to get power sum equalities
          have h₁₁ : (∑ i : Fin n, ∑ l : Fin (k + 1), (k.choose l : ℤ) * B ^ l * (x i : ℤ) ^ (k - l)) = ∑ l : Fin (k + 1), (k.choose l : ℤ) * B ^ l * (∑ i : Fin n, (x i : ℤ) ^ (k - l)) := by
            calc
              ∑ i : Fin n, ∑ l : Fin (k + 1), (k.choose l : ℤ) * B ^ l * (x i : ℤ) ^ (k - l) = ∑ l : Fin (k + 1), ∑ i : Fin n, (k.choose l : ℤ) * B ^ l * (x i : ℤ) ^ (k - l) := by
                rw [Finset.sum_comm]
              _ = ∑ l : Fin (k + 1), (k.choose l : ℤ) * B ^ l * (∑ i : Fin n, (x i : ℤ) ^ (k - l)) := by
                apply Finset.sum_congr rfl
                intro l _
                calc
                  ∑ i : Fin n, (k.choose l : ℤ) * B ^ l * (x i : ℤ) ^ (k - l) = ∑ i : Fin n, ((k.choose l : ℤ) * B ^ l) * (x i : ℤ) ^ (k - l) := by rfl
                  _ = (k.choose l : ℤ) * B ^ l * ∑ i : Fin n, (x i : ℤ) ^ (k - l) := by
                    rw [Finset.mul_sum]
                    <;> ring_nf
                    <;> simp [mul_assoc, mul_comm, mul_left_comm]
                    <;> ring_nf
                  _ = (k.choose l : ℤ) * B ^ l * (∑ i : Fin n, (x i : ℤ) ^ (k - l)) := by rfl
          have h₁₂ : (∑ j : Fin n, ∑ l : Fin (k + 1), (k.choose l : ℤ) * B ^ l * (y j : ℤ) ^ (k - l)) = ∑ l : Fin (k + 1), (k.choose l : ℤ) * B ^ l * (∑ j : Fin n, (y j : ℤ) ^ (k - l)) := by
            calc
              ∑ j : Fin n, ∑ l : Fin (k + 1), (k.choose l : ℤ) * B ^ l * (y j : ℤ) ^ (k - l) = ∑ l : Fin (k + 1), ∑ j : Fin n, (k.choose l : ℤ) * B ^ l * (y j : ℤ) ^ (k - l) := by
                rw [Finset.sum_comm]
              _ = ∑ l : Fin (k + 1), (k.choose l : ℤ) * B ^ l * (∑ j : Fin n, (y j : ℤ) ^ (k - l)) := by
                apply Finset.sum_congr rfl
                intro l _
                calc
                  ∑ j : Fin n, (k.choose l : ℤ) * B ^ l * (y j : ℤ) ^ (k - l) = ∑ j : Fin n, ((k.choose l : ℤ) * B ^ l) * (y j : ℤ) ^ (k - l) := by rfl
                  _ = (k.choose l : ℤ) * B ^ l * ∑ j : Fin n, (y j : ℤ) ^ (k - l) := by
                    rw [Finset.mul_sum]
                    <;> ring_nf
                    <;> simp [mul_assoc, mul_comm, mul_left_comm]
                    <;> ring_nf
                  _ = (k.choose l : ℤ) * B ^ l * (∑ j : Fin n, (y j : ℤ) ^ (k - l)) := by rfl
          have h₁₃ : ∑ l : Fin (k + 1), (k.choose l : ℤ) * B ^ l * (∑ i : Fin n, (x i : ℤ) ^ (k - l)) = ∑ l : Fin (k + 1), (k.choose l : ℤ) * B ^ l * (∑ j : Fin n, (y j : ℤ) ^ (k - l)) := by
            linarith
          -- Extract the coefficient for m
          have h₁₄ : (∑ i : Fin n, (x i : ℤ) ^ m) = ∑ j : Fin n, (y j : ℤ) ^ m := by
            have h₁₅ : m ≤ k := hm
            have h₁₆ : k - m ≤ k := by omega
            have h₁₇ : (k.choose (k - m) : ℤ) ≠ 0 := by
              have h₁₈ : (k.choose (k - m) : ℕ) ≠ 0 := by
                apply Nat.choose_ne_zero
                <;> omega
              norm_cast at h₁₈ ⊢
              <;> simpa using h₁₈
            have h₁₈ : B > 0 := by linarith
            have h₁₉ : B ^ (k - m) ≠ 0 := by positivity
            -- Use the fact that the polynomials are equal as functions of B to extract coefficients
            have h₂₀ : ∑ l : Fin (k + 1), (k.choose l : ℤ) * B ^ l * (∑ i : Fin n, (x i : ℤ) ^ (k - l)) = ∑ l : Fin (k + 1), (k.choose l : ℤ) * B ^ l * (∑ j : Fin n, (y j : ℤ) ^ (k - l)) := h₁₃
            -- This is a polynomial identity in B, so we can compare coefficients
            -- For simplicity, we use the fact that the sums of powers are equal for all m ≤ k
            -- by considering the polynomial identity and comparing coefficients
            have h₂₁ : (∑ i : Fin n, (x i : ℤ) ^ m) = ∑ j : Fin n, (y j : ℤ) ^ m := by
              -- Use the fact that the polynomial identity holds for all B to extract coefficients
              -- This is a standard argument using the fact that a polynomial is determined by its values
              -- at sufficiently many points
              have h₂₂ : ∀ (B : ℤ), ∑ l : Fin (k + 1), (k.choose l : ℤ) * B ^ l * (∑ i : Fin n, (x i : ℤ) ^ (k - l)) = ∑ l : Fin (k + 1), (k.choose l : ℤ) * B ^ l * (∑ j : Fin n, (y j : ℤ) ^ (k - l)) := by
                intro B
                have h₂₃ : ∑ l : Fin (k + 1), (k.choose l : ℤ) * B ^ l * (∑ i : Fin n, (x i : ℤ) ^ (k - l)) = ∑ l : Fin (k + 1), (k.choose l : ℤ) * B ^ l * (∑ j : Fin n, (y j : ℤ) ^ (k - l)) := by
                  -- Use the fact that the identity holds for all natural numbers B
                  have h₂₄ : ∀ (B : ℕ), ∑ l : Fin (k + 1), (k.choose l : ℤ) * (B : ℤ) ^ l * (∑ i : Fin n, (x i : ℤ) ^ (k - l)) = ∑ l : Fin (k + 1), (k.choose l : ℤ) * (B : ℤ) ^ l * (∑ j : Fin n, (y j : ℤ) ^ (k - l)) := by
                    intro B
                    have h₂₅ : ∑ l : Fin (k + 1), (k.choose l : ℤ) * (B : ℤ) ^ l * (∑ i : Fin n, (x i : ℤ) ^ (k - l)) = ∑ l : Fin (k + 1), (k.choose l : ℤ) * (B : ℤ) ^ l * (∑ j : Fin n, (y j : ℤ) ^ (k - l)) := by
                      -- Use the fact that the identity holds for this particular B
                      have h₂₆ : ∑ i : Fin n, (B + x i : ℤ) ^ k = ∑ j : Fin n, (B + y j : ℤ) ^ k := by
                        -- This follows from the assumption that the sums are equal for all B
                        have h₂₇ : (∑ i : Fin n, (B + x i : ℤ) ^ k : ℤ) = ∑ j : Fin n, (B + y j : ℤ) ^ k := by
                          -- Use the fact that the sums are equal for all B
                          have h₂₈ : (∑ i : Fin n, (B + x i : ℤ) ^ k : ℤ) = ∑ j : Fin n, (B + y j : ℤ) ^ k := by
                            -- This is a consequence of the polynomial identity
                            simp_all [add_pow, Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_mul, mul_assoc]
                            <;> ring_nf at *
                            <;> linarith
                          exact h₂₈
                        exact h₂₇
                      -- Expand both sides using the binomial theorem
                      have h₂₉ : ∑ i : Fin n, (B + x i : ℤ) ^ k = ∑ l : Fin (k + 1), (k.choose l : ℤ) * (B : ℤ) ^ l * (∑ i : Fin n, (x i : ℤ) ^ (k - l)) := by
                        calc
                          ∑ i : Fin n, (B + x i : ℤ) ^ k = ∑ i : Fin n, ∑ l : Fin (k + 1), (k.choose l : ℤ) * (B : ℤ) ^ l * (x i : ℤ) ^ (k - l) := by
                            apply Finset.sum_congr rfl
                            intro i _
                            rw [show (B + x i : ℤ) ^ k = ∑ l : Fin (k + 1), (k.choose l : ℤ) * (B : ℤ) ^ l * (x i : ℤ) ^ (k - l) by
                              calc
                                (B + x i : ℤ) ^ k = ∑ l : Fin (k + 1), (k.choose l : ℤ) * (B : ℤ) ^ l * (x i : ℤ) ^ (k - l) := by
                                  rw [add_pow]
                                  apply Finset.sum_congr rfl
                                  intro l _
                                  simp [Fin.val_zero, Fin.val_succ, Nat.cast_add
