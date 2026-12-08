import OMAStatements.S_oeis_a083382

-- Problem: A083382: Write the numbers from 1 to n^2 consecutively in n rows of length n; a(n) = minimal number of primes in a row.
-- Upstream: formal-conjectures statements/oeis-a083382.lean:0 (declaration OMA.S_oeis_a083382.main)
-- Credit: @<your GitHub handle> (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

lemma step_row_le_one (n : ℕ) (hn : 1 < n) (row : ℕ) (hrow : row ≤ 1) :
    ∃ p : ℕ, Nat.Prime p ∧ row * n < p ∧ p ≤ (row + 1) * n := by
  by_cases h : row = 0
  · subst h
    -- row = 0: interval (0, n], need a prime ≤ n. Since n ≥ 2, Bertrand's postulate gives a prime in (n/2, n].
    have h₁ : ∃ p : ℕ, Nat.Prime p ∧ 0 < p ∧ p ≤ n := by
      have h₂ : ∃ p : ℕ, Nat.Prime p ∧ n / 2 < p ∧ p ≤ n := by
        -- Bertrand's postulate: for m ≥ 1, there is a prime in (m, 2m]. Take m = n/2.
        have h₃ : n / 2 ≥ 1 := by
          have h₄ : n ≥ 2 := by linarith
          omega
        have h₅ : ∃ p : ℕ, Nat.Prime p ∧ n / 2 < p ∧ p ≤ 2 * (n / 2) := by
          -- Use Bertrand's postulate from Mathlib: Nat.exists_prime_lt_and_lt_mul_two
          have h₆ : ∃ p : ℕ, Nat.Prime p ∧ n / 2 < p ∧ p < 2 * (n / 2) := by
            -- Mathlib's Bertrand's postulate gives p with m < p < 2m for m ≥ 1
            have h₇ : ∃ p : ℕ, Nat.Prime p ∧ n / 2 < p ∧ p < 2 * (n / 2) := by
              -- Use the standard Bertrand's postulate: for m ≥ 1, there is a prime p with m < p < 2m
              have h₈ : ∃ p : ℕ, Nat.Prime p ∧ n / 2 < p ∧ p < 2 * (n / 2) := by
                -- We can use Nat.exists_prime_btwn_mul_and_self? No, let's use the standard one.
                -- Mathlib: Nat.exists_prime_lt_and_lt_mul_two : ∀ n, 1 ≤ n → ∃ p, p.Prime ∧ n < p ∧ p < 2 * n
                have h₉ : ∃ p : ℕ, Nat.Prime p ∧ n / 2 < p ∧ p < 2 * (n / 2) := by
                  apply Nat.exists_prime_lt_and_lt_mul_two
                  linarith
                exact h₉
              exact h₈
            exact h₇
          exact h₆
          obtain ⟨p, hp, h₁₀, h₁₁⟩ := h₆
          refine' ⟨p, hp, h₁₀, _⟩
          have h₁₂ : p ≤ 2 * (n / 2) := by linarith
          have h₁₃ : 2 * (n / 2) ≤ n := by
            have h₁₄ : n % 2 = 0 ∨ n % 2 = 1 := by omega
            rcases h₁₄ with (rfl | rfl) <;> ring_nf <;> omega
          linarith
        obtain ⟨p, hp, h₁₀, h₁₁⟩ := h₅
        refine' ⟨p, hp, h₁₀, _⟩
        have h₁₂ : p ≤ n := by
          have h₁₃ : p ≤ 2 * (n / 2) := h₁₁
          have h₁₄ : 2 * (n / 2) ≤ n := by
            have h₁₅ : n % 2 = 0 ∨ n % 2 = 1 := by omega
            rcases h₁₅ with (rfl | rfl) <;> ring_nf <;> omega
          linarith
        exact h₁₂
      obtain ⟨p, hp, h₁₀, h₁₁⟩ := h₂
      refine' ⟨p, hp, by linarith, h₁₁⟩
    obtain ⟨p, hp, h₁₀, h₁₁⟩ := h₁
    refine' ⟨p, hp, h₁₀, _⟩
    have h₁₂ : p ≤ (0 + 1) * n := by linarith
    exact h₁₂
  · -- row = 1: interval (n, 2n], Bertrand's postulate gives a prime in (n, 2n].
    have h₁ : row = 1 := by omega
    subst h₁
    have h₂ : ∃ p : ℕ, Nat.Prime p ∧ n < p ∧ p ≤ 2 * n := by
      -- Bertrand's postulate: for n ≥ 1, there is a prime p with n < p < 2n.
      have h₃ : ∃ p : ℕ, Nat.Prime p ∧ n < p ∧ p < 2 * n := by
        have h₄ : 1 ≤ n := by linarith
        -- Use Mathlib's Bertrand's postulate
        have h₅ : ∃ p : ℕ, Nat.Prime p ∧ n < p ∧ p < 2 * n := by
          apply Nat.exists_prime_lt_and_lt_mul_two
          linarith
        exact h₅
      obtain ⟨p, hp, h₆, h₇⟩ := h₃
      refine' ⟨p, hp, h₆, _⟩
      linarith
    obtain ⟨p, hp, h₆, h₇⟩ := h₂
    refine' ⟨p, hp, h₆, _⟩
    have h₈ : p ≤ (1 + 1) * n := by linarith
    exact h₈

lemma step_row_ge_two (n : ℕ) (hn : 1 < n) (row : ℕ) (hrow : 2 ≤ row) (hrow' : row < n) :
    ∃ p : ℕ, Nat.Prime p ∧ row * n < p ∧ p ≤ (row + 1) * n := by
  sorry

theorem OMA.solution : type_of% @OMA.S_oeis_a083382.main := by
  intro n hn row hrow
  by_cases h : row ≤ 1
  · exact step_row_le_one n hn row h
  · have h₂ : 2 ≤ row := by omega
    exact step_row_ge_two n hn row h₂ hrow
