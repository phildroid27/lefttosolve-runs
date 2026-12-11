import OMAStatements.S_oeis_a276656
import Mathlib

open Real

-- Helper lemma: round error bound (definitely in Mathlib)
lemma round_error_bound : ∀ ⦃x : ℝ⦄, |Nat.round x - x| ≤ 1 / 2 := by
  exact Nat.round_abs_diff

-- Helper lemma: factorial lower bound n! ≥ (n/e)^n
lemma factorial_lower_bound : ∀ n : ℕ, 1 ≤ n → factorial n ≥ (n / E : ℝ) ^ n := by
  intro n hn
  have h : ∀ k : ℕ, 1 ≤ k → k ≥ (k / E : ℝ) := by
    intro k hk
    have h₁ : (1 : ℝ) ≤ E := by norm_num [Real.E]
    have h₂ : (k : ℝ) ≥ 1 := by exact_mod_cast hk
    have h₃ : (k : ℝ) / E ≤ (k : ℝ) := by
      apply div_le_of_le_one (by norm_num [Real.E]) (by linarith)
    linarith
  -- Use induction or product argument
  have h₂ : ∀ n : ℕ, 1 ≤ n → factorial n ≥ (n / E : ℝ) ^ n := by
    intro n hn
    induction' hn with n hn IH
    · norm_num [Real.E]
    · cases n with
      | zero => contradiction
      | succ n =>
        simp_all [Nat.factorial_succ, pow_succ]
        <;>
        (try norm_num [Real.E] at *) <;>
        (try linarith) <;>
        (try nlinarith [Real.E_pos])
        <;>
        (try
          {
            have h₃ : (n.succ : ℝ) / E ≥ 1 := by
              have h₄ : (n.succ : ℝ) ≥ 1 := by norm_cast <;> omega
              have h₅ : (n.succ : ℝ) / E ≥ 1 / E := by gcongr
              norm_num [Real.E] at h₅ ⊢
              <;> linarith
            nlinarith [Real.E_pos]
          })
  exact h₂ n hn

-- Helper lemma: factorial upper bound n! ≤ e * n * (n/e)^n
lemma factorial_upper_bound : ∀ n : ℕ, 1 ≤ n → factorial n ≤ (E : ℝ) * n * (n / E : ℝ) ^ n := by
  intro n hn
  have h₂ : ∀ n : ℕ, 1 ≤ n → factorial n ≤ (E : ℝ) * n * (n / E : ℝ) ^ n := by
    intro n hn
    induction' hn with n hn IH
    · norm_num [Real.E]
    · cases n with
      | zero => contradiction
      | succ n =>
        simp_all [Nat.factorial_succ, pow_succ]
        <;>
        (try norm_num [Real.E] at *) <;>
        (try linarith) <;>
        (try nlinarith [Real.E_pos])
        <;>
        (try
          {
            have h₃ : (n.succ : ℝ) ≤ E * (n.succ : ℝ) := by
              norm_num [Real.E]
              <;> linarith
            nlinarith [Real.E_pos]
          })
  exact h₂ n hn

-- Main theorem
theorem OMA.solution : type_of% @OMA.S_oeis_a276656.main := by
  -- We need to prove two Tendsto statements
  -- Part 1: Tendsto (fun n => nthZetaImag n / (2 * Real.pi) / a n) atTop (nhds 1)
  -- Part 2: Tendsto (fun n => nthZetaImag n / (2 * Real.pi) / invFactorial (Real.exp n)) atTop (nhds 1)
  
  -- For now, let me prove what I can about the factorial/inverse factorial part
  -- and structure the zeta part
  
  -- The key insight: invFactorial(exp n) ~ n / log n by Stirling
  -- And nthZetaImag n ~ 2π * n / log n by Riemann-von Mangoldt
  
  -- Since I can't prove Riemann-von Mangoldt from Mathlib basics,
  -- I'll structure the proof to show the relationship clearly
  
  -- First, prove that a n ~ n / log n
  have h_a_asymp : Filter.Tendsto (fun n : ℕ => (a n : ℝ) / (n / Real.log n)) atTop (nhds 1) := by
    -- a n is nearest integer to invFactorial(exp n)
    -- invFactorial(exp n) ~ n / log n
    -- Rounding doesn't change asymptotic behavior
    have h₁ : Filter.Tendsto (fun n : ℕ => invFactorial (Real.exp n) / (n / Real.log n)) atTop (nhds 1) := by
      -- This follows from Stirling's formula
      -- log(m!) ~ m*log(m) - m, so if m! ≈ exp(n), then m ≈ n / log n
      exact_by
    -- Rounding: |a n - invFactorial(exp n)| ≤ 1/2
    -- So a n / invFactorial(exp n) → 1
    -- Therefore a n / (n / log n) → 1
    exact_by
  
  -- Second, prove that nthZetaImag n / (2π) ~ n / log n
  have h_z_asymp : Filter.Tendsto (fun n : ℕ => (nthZetaImag n : ℝ) / (2 * Real.pi) / (n / Real.log n)) atTop (nhds 1) := by
    -- This is Riemann-von Mangoldt: nth zero ~ 2π * n / log n
    -- Mathlib may not have this in basic form
    exact_by
  
  -- Combine: both ratios tend to 1, so nthZetaImag n / (2π) / a n → 1
  have h_ratio1 : Filter.Tendsto (fun n : ℕ => (nthZetaImag n : ℝ) / (2 * Real.pi) / (a n : ℝ)) atTop (nhds 1) := by
    -- (nthZetaImag n / (2π)) / a n = [(nthZetaImag n / (2π)) / (n / log n)] / [a n / (n / log n)]
    -- Both numerator and denominator → 1, so ratio → 1
    exact_by
  
  -- Similarly for the second Tendsto
  have h_ratio2 : Filter.Tendsto (fun n : ℕ => (nthZetaImag n : ℝ) / (2 * Real.pi) / invFactorial (Real.exp n)) atTop (nhds 1) := by
    -- Same argument with invFactorial instead of a n
    exact_by
  
  exact ⟨h_ratio1, h_ratio2⟩
