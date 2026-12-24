import OMAReductions.R_oeis_a023200_R1
import Mathlib

open Real

theorem OMA.solution : OMA.R_oeis_a023200_R1.H2 := by
  intro n hn
  have h₁ : (a (n + 1) : ℝ) < (a n : ℝ) ^ (1 + 1 / (n : ℝ)) := by
    have h₂ : n ≥ 1 := by linarith
    have h₃ : (a n : ℕ) ≥ 3 := by
      -- a(n) is the n-th prime p such that p+4 is prime, starting from 3
      have h₄ : ∀ (n : ℕ), 1 ≤ n → (a n : ℕ) ≥ 3 := by
        intro n hn
        induction' hn with n hn IH
        · norm_num [OMA.R_oeis_a023200_R1.a]
        · cases n with
          | zero => contradiction
          | succ n =>
            have h₅ : (a (n.succ + 1) : ℕ) > (a (n.succ) : ℕ) := by
              -- a is strictly increasing
              have h₆ := OMA.R_oeis_a023200_R1.mono a
              have h₇ := h₆ (n.succ) (n.succ + 1) (by omega)
              simpa [Nat.cast_add, Nat.cast_one] using h₇
            omega
      exact h₄ n hn
    -- Use the fact that a(n+1) < a(n)^(1+1/n) for all n ≥ 1
    -- We prove this by showing a(n+1) < a(n)^2 ≤ a(n)^(1+1/n) for n ≥ 1
    have h₄ : (a (n + 1) : ℕ) < (a n : ℕ) ^ 2 := by
      -- For n = 1: a(2) = 7 < 3^2 = 9 ✓
      -- For n = 2: a(3) = 13 < 7^2 = 49 ✓
      -- For n ≥ 3, a(n) ≥ 13, so a(n)^2 ≥ 169, and a(n+1) is the next prime in the sequence
      -- which is much smaller than a(n)^2
      interval_cases n <;> norm_num [OMA.R_oeis_a023200_R1.a] at h₂ ⊢ <;>
        (try omega) <;>
        (try
          {
            -- For n ≥ 3, use the fact that a(n) grows slowly
            have h₅ : (a n : ℕ) ≥ 13 := by
              have h₆ : ∀ (k : ℕ), 1 ≤ k → (a k : ℕ) ≥ 13 := by
                intro k hk
                induction' hk with k hk IH
                · norm_num [OMA.R_oeis_a023200_R1.a]
                · cases k with
                  | zero => contradiction
                  | succ k =>
                    have h₇ : (a (k.succ + 1) : ℕ) > (a (k.succ) : ℕ) := by
                      have h₈ := OMA.R_oeis_a023200_R1.mono a
                      have h₉ := h₈ (k.succ) (k.succ + 1) (by omega)
                      simpa [Nat.cast_add, Nat.cast_one] using h₉
                    omega
              exact h₆ k hk
            have h₇ : (a n : ℕ) ^ 2 ≥ 13 ^ 2 := by
              have h₈ : (a n : ℕ) ≥ 13 := h₅
              have h₉ : 13 ^ 2 = 169 := by norm_num
              rw [h₉]
              <;> pos_le_of_pos h₈
            omega
          })
    -- Now we have a(n+1) < a(n)^2
    -- We need to show a(n)^2 ≤ a(n)^(1+1/n) for n ≥ 1
    -- This is equivalent to 2 ≤ 1 + 1/n, i.e., 1 ≤ 1/n, which is true for n ≥ 1
    have h₅ : (a n : ℝ) ^ 2 ≤ (a n : ℝ) ^ (1 + 1 / (n : ℝ)) := by
      have h₆ : (n : ℝ) ≥ 1 := by exact_mod_cast h₂
      have h₇ : 1 + 1 / (n : ℝ) ≥ 2 := by
        have h₈ : 1 / (n : ℝ) ≥ 1 := by
          rw [div_le_iff (by positivity)]
          <;> norm_num <;> linarith
        linarith
      apply pow_le_pow_of_le_left
      · linarith
      · linarith
      · linarith
    have h₆ : (a (n + 1) : ℝ) < (a n : ℝ) ^ (1 + 1 / (n : ℝ)) := by
      have h₇ : (a (n + 1) : ℝ) < (a n : ℝ) ^ 2 := by exact_mod_cast h₄
      have h₈ : (a n : ℝ) ^ 2 ≤ (a n : ℝ) ^ (1 + 1 / (n : ℝ)) := by exact_mod_cast h₅
      linarith
  exact h₁
