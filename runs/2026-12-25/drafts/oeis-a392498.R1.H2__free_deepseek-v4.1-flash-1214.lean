import OMAReductions.R_oeis_a392498_R1

theorem OMA.solution : OMA.R_oeis_a392498_R1.H2 := by
  intro q e b t hq hq12 he hodd hnq hn3 hcard hdiv hsum htarget htarget'
  have h₁ : False := by
    have h₂ : q.Prime := hq
    have h₃ : q % 12 = 1 := hq12
    have h₄ : e % 4 = 1 := he
    have h₅ : Odd b := hodd
    have h₆ : ¬q ∣ b := hnq
    have h₇ : ¬3 ∣ b := hn3
    have h₈ : 7 ≤ (q ^ e * b ^ 2).primeFactors.card := hcard
    have h₉ : q + 1 ∣ 2 * b ^ 2 := hdiv
    have h₁₀ : ∀ d : ℕ, d ∣ b → (q + 1) * (∑ i ∈ (d ^ 2).divisors, i) ≤ 2 * q * d ^ 2 := hsum
    have h₁₁ : (∑ i ∈ Finset.range (e + 1), q ^ i) * t = 2 * b ^ 2 := htarget
    have h₁₂ : (∑ d ∈ (b ^ 2).divisors, d) ≠ q ^ e * t := htarget'
    
    -- q is prime and q ≡ 1 mod 12, so q ≥ 13
    have h₁₃ : q ≥ 13 := by
      by_contra h₁₄
      have h₁₅ : q ≤ 12 := by omega
      have h₁₆ : q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 11 := by
        interval_cases q <;> norm_num at h₂ ⊢ <;> omega
      rcases h₁₆ with (h₁₆ | h₁₆ | h₁₆ | h₁₆ | h₁₆ | h₁₆)
      · norm_num at h₂ ⊢
      · norm_num at h₂ ⊢
      · norm_num at h₂ ⊢
      · norm_num at h₂ ⊢
      · norm_num at h₂ ⊢
      · norm_num at h₂ ⊢
    
    -- (1 + q) * t ≤ 2 * b² from the sum condition
    have h₁₄ : (1 + q) * t ≤ 2 * b ^ 2 := by
      have h₁₅ : ∑ i ∈ Finset.range (e + 1), q ^ i ≥ 1 + q := by
        have h₁₆ : e ≥ 1 := by
          by_contra h₁₇
          have h₁₈ : e = 0 := by omega
          rw [h₁₈] at he
          norm_num at he
          <;> omega
        calc
          ∑ i ∈ Finset.range (e + 1), q ^ i ≥ ∑ i ∈ Finset.range 2, q ^ i := by
            have h₁₇ : Finset.range 2 ⊆ Finset.range (e + 1) := by
              rw [Finset.range_subset_range]
              <;> omega
            exact Finset.sum_le_sum_of_subset_of_nonneg h₁₇ (fun _ _ => by positivity)
          _ = 1 + q := by
            simp [Finset.sum_range_succ, pow_succ]
            <;> ring_nf
            <;> simp_all
            <;> omega
      calc
        (1 + q) * t ≤ (∑ i ∈ Finset.range (e + 1), q ^ i) * t := by
          have h₁₆ : 1 + q ≤ ∑ i ∈ Finset.range (e + 1), q ^ i := h₁₅
          have h₁₇ : 0 ≤ t := by positivity
          nlinarith
        _ = 2 * b ^ 2 := by linarith
    
    -- Use the divisor sum bound with d = b
    have h₁₅ : b ∣ b := by simp
    have h₁₆ : (q + 1) * (∑ i ∈ (b ^ 2).divisors, i) ≤ 2 * q * b ^ 2 := by
      have h₁₇ := h₁₀ b h₁₅
      simpa using h₁₇
    
    -- b² + 1 ≤ ∑ d ∈ (b²).divisors, d
    have h₁₇ : b ^ 2 + 1 ≤ ∑ d ∈ (b ^ 2).divisors, d := by
      have h₁₈ : 1 ∣ (b ^ 2) := by simp
      have h₁₉ : b ^ 2 ∣ (b ^ 2) := by simp
      have h₂₀ : 1 ∈ (b ^ 2).divisors := by
        rw [Nat.mem_divisors]
        <;> simp_all
        <;> omega
      have h₂₁ : b ^ 2 ∈ (b ^ 2).divisors := by
        rw [Nat.mem_divisors]
        <;> simp_all
        <;> omega
      have h₂₂ : 1 ≠ b ^ 2 := by
        by_contra h₂₃
        have h₂₄ : b ^ 2 = 1 := by linarith
        have h₂₅ : b ≤ 1 := by nlinarith
        interval_cases b <;> simp_all
        <;> omega
      have h₂₃ : ∑ d ∈ (b ^ 2).divisors, d ≥ 1 + b ^ 2 := by
        calc
          ∑ d ∈ (b ^ 2).divisors, d ≥ ∑ d ∈ {1, b ^ 2}, d := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · -- prove {1, b²} ⊆ divisors (b²)
              have h₂₄ : {1, b ^ 2} ⊆ (b ^ 2).divisors := by
                intro x hx
                simp only [Finset.mem_insert, Finset.mem_singleton_iff] at hx ⊢
                rcases hx with (rfl | rfl)
                · -- x = 1
                  rw [Nat.mem_divisors]
                  <;> simp_all
                  <;> omega
                · -- x = b²
                  rw [Nat.mem_divisors]
                  <;> simp_all
                  <;> omega
              exact h₂₄
            · intro x hx _
              simp only [Finset.mem_insert, Finset.mem_singleton_iff] at hx ⊢
              rcases hx with (rfl | rfl)
              · -- x = 1
                simp_all
                <;> omega
              · -- x = b²
                simp_all
                <;> omega
          _ = 1 + b ^ 2 := by
            have h₂₄ : 1 ≠ b ^ 2 := h₂₂
            simp [Finset.sum_insert, h₂₄]
            <;> ring_nf
            <;> simp_all
            <;> omega
      linarith
    
    -- Combine inequalities
    have h₁₈ : (q + 1) * (b ^ 2 + 1) ≤ (q + 1) * (∑ d ∈ (b ^ 2).divisors, d) := by
      have h₁₉ : b ^ 2 + 1 ≤ ∑ d ∈ (b ^ 2).divisors, d := h₁₇
      have h₂₀ : 0 ≤ q + 1 := by positivity
      nlinarith
    
    have h₁₉ : (q + 1) * (∑ d ∈ (b ^ 2).divisors, d) ≤ 2 * q * b ^ 2 := h₁₆
    
    have h₂₀ : (q + 1) * (b ^ 2 + 1) ≤ 2 * q * b ^ 2 := by linarith
    
    -- Show (q+1)*(b²+1) > 2*q*b² for q ≥ 13
    have h₂₁ : (q + 1) * (b ^ 2 + 1) > 2 * q * b ^ 2 := by
      have h₂₂ : (q + 1) * (b ^ 2 + 1) - 2 * q * b ^ 2 > 0 := by
        nlinarith [sq_nonneg (b - 1), sq_nonneg (q - 13)]
      nlinarith
    
    linarith
  exact h₁
