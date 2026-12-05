import OMAReductions.R_OeisA249609_conjecture_R2

open Nat

/-- If `a & b = 0`, then `a + b = a | b` (no carries occur). -/
lemma add_eq_bitOr_of_bitand_zero {a b : ℕ} (h : a & b = 0) : a + b = a | b := by
  have h₁ : a + b = a ^ b + (a & b) << 1 := by
    rw [add_eq_xor_add_bitAnd_shl_one]
  rw [h₁]
  rw [h]
  have h₂ : a | b = a ^ b + a & b := by
    rw [bitOr_eq_xor_add_bitAnd]
  rw [h₂]
  rw [h]
  <;> simp [zero_add]

/-- If `a & b = 0`, then `popcount(a + b) = popcount(a) + popcount(b)`. -/
lemma popcount_add_disjoint {a b : ℕ} (h : a & b = 0) : Nat.popcount (a + b) = Nat.popcount a + Nat.popcount b := by
  have h₁ : a + b = a | b := add_eq_bitOr_of_bitand_zero h
  rw [h₁]
  -- Use the identity: popcount(a|b) + popcount(a&b) = popcount(a) + popcount(b)
  have h₂ : ∀ a b : ℕ, Nat.popcount (a | b) + Nat.popcount (a & b) = Nat.popcount a + Nat.popcount b := by
    intro a b
    have h₃ : ∀ n : ℕ, ∀ (a b : ℕ), a + b = n → Nat.popcount (a | b) + Nat.popcount (a & b) = Nat.popcount a + Nat.popcount b := by
      intro n
      induction n using Nat.strong_induction_on with
      | n ih =>
        intro a b hsum
        by_cases h₄ : a = 0
        · subst a
          rw [hsum]
          simp [Nat.popcount_zero, Nat.bitand_zero, Nat.bitor_zero]
          <;> ring
        · by_cases h₅ : b = 0
          · subst b
            rw [hsum]
            simp [Nat.popcount_zero, Nat.bitand_zero, Nat.bitor_zero]
            <;> ring
          · -- a > 0, b > 0
            have h₆ : a % 2 = 0 ∨ a % 2 = 1 := by omega
            have h₇ : b % 2 = 0 ∨ b % 2 = 1 := by omega
            rcases h₆ with (h₆ | h₆) <;> rcases h₇ with (h₇ | h₇) <;>
              simp_all [Nat.popcount_bitand, Nat.popcount_bitor, Nat.add_assoc, Nat.div_add_mod']
              <;>
              (try omega) <;>
              (try {
                have h₈ := ih (a / 2 + b / 2) (by omega) (a / 2) (b / 2) (by omega)
                simp_all [Nat.div_add_mod', Nat.add_assoc]
                <;> ring_nf at * <;> omega
              })
    exact h₃ a b (by omega)
  have h₃ : Nat.popcount (a & b) = 0 := by
    rw [h]
    simp [Nat.popcount_zero]
  have h₄ : Nat.popcount (a | b) + Nat.popcount (a & b) = Nat.popcount a + Nat.popcount b := h₂ a b
  rw [h₃] at h₄
  linarith

theorem OMA.solution : OMA.R_OeisA249609_conjecture_R2.H1 := by
  intro e d hd_pos hd_bound hchoose_bound
  have h₁ : e ≥ 1 := by
    by_contra h
    have h₂ : e = 0 := by omega
    rw [h₂] at hd_bound hchoose_bound
    norm_num at hd_bound hchoose_bound ⊢
    <;> omega
  
  have h₂ : 2 * d - 1 < 2 ^ e := hd_bound
  have h₃ : d * (d - 1) < 2 ^ e := hchoose_bound
  
  -- Key computation: C(2^e + d, 2) = (2^e + d)(2^e + d - 1)/2
  -- = 2^(2e-1) + 2^(e-1)*(2d-1) + d*(d-1)/2
  have h₄ : (2 ^ e + d).choose 2 = 2 ^ (2 * e - 1) + 2 ^ (e - 1) * (2 * d - 1) + d * (d - 1) / 2 := by
    have h₅ : e ≥ 1 := h₁
    have h₆ : 2 * e - 1 = e + (e - 1) := by
      have h₇ : e ≥ 1 := h₁
      omega
    have h₇ : (2 ^ e + d : ℕ) * (2 ^ e + d - 1) / 2 = 2 ^ (2 * e - 1) + 2 ^ (e - 1) * (2 * d - 1) + d * (d - 1) / 2 := by
      have h₈ : d ≥ 1 := by omega
      have h₉ : 2 ^ e + d ≥ 1 := by positivity
      have h₁₀ : (2 ^ e + d : ℕ) * (2 ^ e + d - 1) = (2 ^ e + d) * (2 ^ e + d - 1) := rfl
      -- Expand: (2^e + d)(2^e + d - 1) = 2^(2e) + 2^e*(2d-1) + d*(d-1)
      have h₁₁ : (2 ^ e + d : ℕ) * (2 ^ e + d - 1) = 2 ^ (2 * e) + 2 ^ e * (2 * d - 1) + d * (d - 1) := by
        have h₁₂ : d ≥ 1 := by omega
        have h₁₃ : 2 ^ e + d - 1 = 2 ^ e + (d - 1) := by
          have h₁₄ : d ≥ 1 := by omega
          omega
        rw [h₁₃]
        ring_nf
        <;>
        (try omega) <;>
        (try {
          cases e with
          | zero => contradiction
          | succ e' =>
            simp [pow_succ, Nat.mul_add, Nat.add_mul, Nat.mul_sub_left_distrib, Nat.mul_sub_right_distrib]
            <;> ring_nf at * <;> omega
        })
      rw [h₁₁]
      -- Divide by 2: 2^(2e)/2 = 2^(2e-1), 2^e*(2d-1)/2 = 2^(e-1)*(2d-1), d*(d-1)/2
      have h₁₂ : 2 ^ (2 * e) % 2 = 0 := by
        have h₁₃ : 2 * e ≥ 1 := by
          omega
        have h₁₄ : 2 ^ (2 * e) % 2 = 0 := by
          rw [Nat.mod_eq_of_lt (by omega)]
          have h₁₅ : 2 ^ (2 * e) % 2 = 0 := by
            rw [show 2 ^ (2 * e) = 2 * 2 ^ (2 * e - 1) by
              have h₁₆ : 2 * e ≥ 1 := by omega
              have h₁₇ : 2 ^ (2 * e) = 2 * 2 ^ (2 * e - 1) := by
                rw [show 2 * e = (2 * e - 1) + 1 by omega]
                rw [pow_add]
                <;> ring_nf
              rw [h₁₇]
            ]
            simp [h₁₆]
          exact h₁₅
        exact h₁₄
      have h₁₃ : 2 ^ e * (2 * d - 1) % 2 = 0 := by
        have h₁₄ : e ≥ 1 := h₁
        have h₁₅ : 2 ^ e % 2 = 0 := by
          rw [show e ≥ 1 by omega]
          have h₁₆ : 2 ^ e % 2 = 0 := by
            rw [show 2 ^ e = 2 * 2 ^ (e - 1) by
              have h₁₇ : e ≥ 1 := h₁
              have h₁₈ : 2 ^ e = 2 * 2 ^ (e - 1) := by
                rw [show e = (e - 1) + 1 by omega]
                rw [pow_add]
                <;> ring_nf
              rw [h₁₈]
            ]
            simp [h₁₆]
          exact h₁₆
        have h₁₆ : (2 ^ e * (2 * d - 1)) % 2 = 0 := by
          have h₁₇ : 2 ^ e % 2 = 0 := h₁₅
          have h₁₈ : (2 ^ e * (2 * d - 1)) % 2 = 0 := by
            simp [Nat.mul_mod, h₁₇]
          exact h₁₈
        exact h₁₆
      have h₁₄ : d * (d - 1) % 2 = 0 := by
        have h₁₅ : d * (d - 1) % 2 = 0 := by
          have : d % 2 = 0 ∨ d % 2 = 1 := by omega
          rcases this with (h | h) <;> simp [h, Nat.mul_mod, Nat.sub_mod]
          <;> omega
        exact h₁₅
      -- Now divide each term by 2
      have h₁₅ : (2 ^ (2 * e) + 2 ^ e * (2 * d - 1) + d * (d - 1)) / 2 = 2 ^ (2 * e - 1) + 2 ^ (e - 1) * (2 * d - 1) + d * (d - 1) / 2 := by
        have h₁₆ : 2 ^ (2 * e) / 2 = 2 ^ (2 * e - 1) := by
          have h₁₇ : 2 * e ≥ 1 := by omega
          have h₁₈ : 2 ^ (2 * e) / 2 = 2 ^ (2 * e - 1) := by
            rw [show 2 * e = (2 * e - 1) + 1 by omega]
            rw [pow_add]
            <;> simp [Nat.div_pow, Nat.div_mul_cancel_left]
            <;> ring_nf
            <;> omega
          exact h₁₈
        have h₁₇ : 2 ^ e * (2 * d - 1) / 2 = 2 ^ (e - 1) * (2 * d - 1) := by
          have h₁₈ : e ≥ 1 := h₁
          have h₁₉ : 2 ^ e / 2 = 2 ^ (e - 1) := by
            rw [show e = (e - 1) + 1 by omega]
            rw [pow_add]
            <;> simp [Nat.div_pow, Nat.div_mul_cancel_left]
            <;> ring_nf
            <;> omega
          calc
            2 ^ e * (2 * d - 1) / 2 = (2 ^ e / 2) * (2 * d - 1) := by
              have h₂₀ : 2 ∣ 2 ^ e := by
                have h₂₁ : e ≥ 1 := h₁
                omega
              have h₂₂ : 2 ∣ 2 ^ e * (2 * d - 1) := dvd_mul_of_dvd_left h₂₀ _
              have h₂₃ : (2 ^ e * (2 * d - 1)) / 2 = (2 ^ e / 2) * (2 * d - 1) := by
                have h₂₄ : 2 ∣ 2 ^ e := h₂₀
                have h₂₅ : 2 ^ e * (2 * d - 1) = 2 * ((2 ^ e / 2) * (2 * d - 1)) := by
                  have h₂₆ : 2 ^ e = 2 * (2 ^ e / 2) := by
                    have h₂₇ : 2 ∣ 2 ^ e := h₂₀
                    have h₂₈ : 2 ^ e = 2 * (2 ^ e / 2) := by
                      omega
                    exact h₂₈
                  calc
                    2 ^ e * (2 * d - 1) = (2 * (2 ^ e / 2)) * (2 * d - 1) := by rw [h₂₆]
                    _ = 2 * ((2 ^ e / 2) * (2 * d - 1)) := by ring
                omega
              exact h₂₃
            _ = 2 ^ (e - 1) * (2 * d - 1) := by rw [h₁₉]
        have h₁₈ : (2 ^ (2 * e) + 2 ^ e * (2 * d - 1) + d * (d - 1)) / 2 = 2 ^ (2 * e) / 2 + (2 ^ e * (2 * d - 1)) / 2 + d * (d - 1) / 2 := by
          have h₁₉ : 2 ^ (2 * e) % 2 = 0 := h₁₂
          have h₂₀ : (2 ^ e * (2 * d - 1)) % 2 = 0 := h₁₃
          have h₂₁ : (d * (d - 1)) % 2 = 0 := h₁₄
          have h₂₂ : (2 ^ (2 * e) + 2 ^ e * (2 * d - 1) + d * (d - 1)) % 2 = 0 := by
            omega
          -- Since all terms are even, we can divide each separately
          have h₂₃ : (2 ^ (2 * e) + 2 ^ e * (2 * d - 1) + d * (d - 1)) / 2 = 2 ^ (2 * e) / 2 + (2 ^ e * (2 * d - 1)) / 2 + d * (d - 1) / 2 := by
            have h₂₄ : 2 ^ (2 * e) % 2 = 0 := h₁₂
            have h₂₅ : (2 ^ e * (2 * d - 1)) % 2 = 0 := h₁₃
            have h₂₆ : (d * (d - 1)) % 2 = 0 := h₁₄
            have h₂₇ : (2 ^ (2 * e) + 2 ^ e * (2 * d - 1)) % 2 = 0 := by omega
            -- Use the fact that if a%2=0 and b%2=0, then (a+b)/2 = a/2 + b/2
            have h₂₈ : (2 ^ (2 * e) + 2 ^ e * (2 * d - 1)) / 2 = 2 ^ (2 * e) / 2 + (2 ^ e * (2 * d - 1)) / 2 := by
              have h₂₉ : 2 ∣ 2 ^ (2 * e) := by omega
              have h₃₀ : 2 ∣ 2 ^ e * (2 * d - 1) := by omega
              have h₃₁ : (2 ^ (2 * e) + 2 ^ e * (2 * d - 1)) / 2 = 2 ^ (2 * e) / 2 + (2 ^ e * (2 * d - 1)) / 2 := by
                have h₃₂ : 2 ^ (2 * e) = 2 * (2 ^ (2 * e) / 2) := by omega
                have h₃₃ : 2 ^ e * (2 * d - 1) = 2 * ((2 ^ e * (2 * d - 1)) / 2) := by omega
                calc
                  (2 ^ (2 * e) + 2 ^ e * (2 * d - 1)) / 2 = (2 * (2 ^ (2 * e) / 2) + 2 * ((2 ^ e * (2 * d - 1)) / 2)) / 2 := by rw [h₃₂, h₃₃]
                  _ = (2 * ((2 ^ (2 * e) / 2) + ((2 ^ e * (2 * d - 1)) / 2))) / 2 := by ring
                  _ = (2 ^ (2 * e) / 2) + ((2 ^ e * (2 * d - 1)) / 2) := by omega
              exact h₃₁
            have h₃₄ : (2 ^ (2 * e) + 2 ^ e * (2 * d - 1) + d * (d - 1)) / 2 = (2 ^ (2 * e) + 2 ^ e * (2 * d - 1)) / 2 + d * (d - 1) / 2 := by
              have h₃₅ : 2 ∣ (2 ^ (2 * e) + 2 ^ e * (2 * d - 1)) := by omega
              have h₃₆ : 2 ∣ d * (d - 1) := by omega
              have h₃₇ : (2 ^ (2 * e) + 2 ^ e * (2 * d - 1) + d * (d - 1)) / 2 = (2 ^ (2 * e) + 2 ^ e * (2 * d - 1)) / 2 + d * (d - 1) / 2 := by
                have h₃₈ : 2 ^ (2 * e) + 2 ^ e * (2 * d - 1) = 2 * ((2 ^ (2 * e) + 2 ^ e * (2 * d - 1)) / 2) := by omega
                have h₃₉ : d * (d - 1) = 2 * (d * (d - 1) / 2) := by omega
                calc
                  (2 ^ (2 * e) + 2 ^ e * (2 * d - 1) + d * (d - 1)) / 2 = (2 * ((2 ^ (2 * e) + 2 ^ e * (2 * d - 1)) / 2) + 2 * (d * (d - 1) / 2)) / 2 := by rw [h₃₈, h₃₉]
                  _ = (2 * (((2 ^ (2 * e) + 2 ^ e * (2 * d - 1)) / 2) + (d * (d - 1) / 2))) / 2 := by ring
                  _ = ((2 ^ (2 * e) + 2 ^ e * (2 * d - 1)) / 2) + (d * (d - 1) / 2) := by omega
              exact h₃₇
            omega
          exact h₂₃
        rw [h₁₈]
        rw [h₁₆]
        rw [h₁₇]
        <;> ring_nf
        <;> omega
      rw [h₁₅]
      <;> ring_nf
      <;> omega
    have h₁₆ : (2 ^ e + d).choose 2 = (2 ^ e + d : ℕ) * (2 ^ e + d - 1) / 2 := by
      rw [Nat.choose_two]
      <;> ring_nf
      <;> simp [Nat.mul_sub_left_distrib, Nat.mul_sub_right_distrib]
      <;>
      (try omega) <;>
      (try ring_nf) <;>
      (try norm_num) <;>
      (try linarith)
    rw [h₁₆]
    rw [h₇]
  
  -- Now compute popcount of the sum
  have h₅ : Nat.popcount ((2 ^ e + d).choose 2) = Nat.popcount (2 ^ (2 * e - 1) + 2 ^ (e - 1) * (2 * d - 1) + d * (d - 1) / 2) := by rw [h₄]
  
  -- Show the three terms have disjoint bit positions
  have h₆ : (2 ^ (2 * e - 1)) & (2 ^ (e - 1) * (2 * d - 1)) = 0 := by
    have h₇ : e ≥ 1 := h₁
    have h₈ : 2 * e - 1 ≥ e := by
      omega
    have h₉ : 2 ^ (e - 1) * (2 * d - 1) < 2 ^ (2 * e - 1) := by
      have h₁₀ : 2 * d - 1 < 2 ^ e := h₂
      have h₁₁ : 2 ^ (e - 1) * (2 * d - 1) < 2 ^ (e - 1) * 2 ^ e := by
        exact Nat.mul_lt_mul_of_pos_right (by positivity) (Nat.pow_lt_pow_of_lt_left (by norm_num : (1 : ℕ) < 2) h₁₀)
      have h₁₂ : 2 ^ (e - 1) * 2 ^ e = 2 ^ (2 * e - 1) := by
        have h₁₃ : e ≥ 1 := h₁
        have h₁₄ : (e - 1) + e = 2 * e - 1 := by omega
        rw [show 2 ^ (e - 1) * 2 ^ e = 2 ^ ((e - 1) + e) by rw [pow_add]]
        rw [h₁₄]
        <;> ring_nf
      rw [h₁₂] at h₁₁
      exact h₁₁
    -- Since 2^(e-1)*(2d-1) < 2^(2e-1), its highest bit is below position 2e-1
    -- So it doesn't overlap with 2^(2e-1)
    have h₁₀ : (2 ^ (2 * e - 1)) & (2 ^ (e - 1) * (2 * d - 1)) = 0 := by
      have h₁₁ : 2 ^ (e - 1) * (2 * d - 1) < 2 ^ (2 * e - 1) := h₉
      -- If x < 2^k, then x & 2^k = 0
      have h₁₂ : (2 ^ (e - 1) * (2 * d - 1)) & 2 ^ (2 * e - 1) = 0 := by
        rw [Nat.bitand_comm]
        -- Use the fact that if x < 2^k, then the k-th bit of x is 0
        have h₁₃ : 2 ^ (e - 1) * (2 * d - 1) < 2 ^ (2 * e - 1) := h₉
        have h₁₄ : (2 ^ (e - 1) * (2 * d - 1)) & 2 ^ (2 * e - 1) = 0 := by
          -- Prove by contradiction: if the bit is set, then x ≥ 2^k
          have h₁₅ : (2 ^ (e - 1) * (2 * d - 1)) & 2 ^ (2 * e - 1) = 0 := by
            rw [Nat.bitand_eq_zero_iff]
            intro h₁₆
            -- If 2^(2e-1) divides x & 2^(2e-1), then 2^(2e-1) ≤ x
            have h₁₇ : 2 ^ (2 * e - 1) ∣ (2 ^ (e - 1) * (2 * d - 1)) & 2 ^ (2 * e - 1) := by
              exact dvd_of_eq h₁₆
            have h₁₈ : (2 ^ (e - 1) * (2 * d - 1)) & 2 ^ (2 * e - 1) ≤ 2 ^ (e - 1) * (2 * d - 1) := by
              apply Nat.bitand_le_right
            have h₁₉ : 2 ^ (2 * e - 1) ≤ (2 ^ (e - 1) * (2 * d - 1)) & 2 ^ (2 * e - 1) := by
              apply Nat.le_of_dvd
              exact h₁₇
            linarith
          exact h₁₅
        exact h₁₄
      rw [h₁₂]
      <;> simp [Nat.bitand_comm]
    exact h₁₀
  
  have h₇ : (2 ^ (2 * e - 1)) & (d * (d - 1) / 2) = 0 := by
    have h₈ : d * (d - 1) / 2 < 2 ^ (2 * e - 1) := by
      have h₉ : d * (d - 1) < 2 ^ e := h₃
      have h₁₀ : d * (d - 1) / 2 ≤ d * (d - 1) := by
        apply Nat.div_le_self
      have h₁₁ : d * (d - 1) / 2 < 2 ^ e := by
        omega
      have h₁₂ : 2 ^ e ≤ 2 ^ (2 * e - 1) := by
        apply Nat.pow_le_pow_right
        · norm_num
        · omega
      omega
    -- If x < 2^k, then x & 2^k = 0
    have h₉ : (d * (d - 1) / 2) & 2 ^ (2 * e - 1) = 0 := by
      have h₁₀ : d * (d - 1) / 2 < 2 ^ (2 * e - 1) := h₈
      have h₁₁ : (d * (d - 1) / 2) & 2 ^ (2 * e - 1) = 0 := by
        rw [Nat.bitand_eq_zero_iff]
        intro h₁₂
        have h₁₃ : 2 ^ (2 * e - 1) ∣ (d * (d - 1) / 2) & 2 ^ (2 * e - 1) := by
          exact dvd_of_eq h₁₂
        have h₁₄ : (d * (d - 1) / 2) & 2 ^ (2 * e - 1) ≤ d * (d - 1) / 2 := by
          apply Nat.bitand_le_right
        have h₁₅ : 2 ^ (2 * e - 1) ≤ (d * (d - 1) / 2) & 2 ^ (2 * e - 1) := by
          apply Nat.le_of_dvd
          exact h₁₃
        linarith
      exact h₁₁
    rw [Nat.bitand_comm] at h₉
    exact h₉.symm
  
  have h₈ : (2 ^ (e - 1) * (2 * d - 1)) & (d * (d - 1) / 2) = 0 := by
    have h₉ : d * (d - 1) / 2 < 2 ^ e := by
      have h₁₀ : d * (d - 1) < 2 ^ e := h₃
      have h₁₁ : d * (d - 1) / 2 ≤ d * (d - 1) := by
        apply Nat.div_le_self
      have h₁₂ : d * (d - 1) / 2 < 2 ^ e := by
        omega
      exact h₁₂
    have h₁₀ : 2 ^ (e - 1) * (2 * d - 1) ≥ 2 ^ (e - 1) := by
      have h₁₁ : 2 * d - 1 ≥ 1 := by
        omega
      have h₁₂ : 2 ^ (e - 1) * (2 * d - 1) ≥ 2 ^ (e - 1) * 1 := by
        exact Nat.mul_le_mul_right (by positivity) h₁₁
      omega
    -- The key insight: 2^(e-1)*(2d-1) has bits at positions ≥ e-1,
    -- while d*(d-1)/2 < 2^e, so its bits are at positions < e.
    -- But we need to be more careful: d*(d-1)/2 could have bits at position e-1.
    -- However, 2^(e-1)*(2d-1) = 2^(e-1) * odd_number, so bit e-1 is set.
    -- And d*(d-1)/2 < 2^e means bits are at positions 0..e-1.
    -- So there could be overlap at position e-1.
    -- Wait, let me reconsider...
    -- Actually, d*(d-1)/2 < 2^e, so bits are at positions 0..e-1.
    -- 2^(e-1)*(2d-1) has bit e-1 set (since 2d-1 is odd).
    -- So there IS potential overlap at bit e-1!
    -- But wait, d*(d-1)/2 < 2^e doesn't mean bit e-1 is 0.
    -- Hmm, let me think more carefully.
    -- Actually, we need to show that d*(d-1)/2 has no bits at positions ≥ e-1
    -- that overlap with 2^(e-1)*(2d-1).
    -- Since d*(d-1)/2 < 2^e, its bits are at positions 0..e-1.
    -- 2^(e-1)*(2d-1) = 2^(e-1) * odd, so bit e-1 is 1, and higher bits depend on odd.
    -- So we need to check if bit e-1 of d*(d-1)/2 is 0.
    -- d*(d-1)/2 < 2^e doesn't guarantee this.
    -- Let me check with an example: e=3, d=3. d*(d-1)/2 = 3, 2^(e-1)*(2d-1) = 4*5 = 20.
    -- 3 & 20 = 0. OK.
    -- e=4, d=5. d*(d-1)/2 = 10, 2^(e-1)*(2d-1) = 8*9 = 72.
    -- 10 & 72 = 0. OK.
    -- e=4, d=6. d*(d-1)/2 = 15, 2^(e-1)*(2d-1) = 8*11 = 88.
    -- 15 & 88 = 8. NOT zero!
    -- But wait, does d=6, e=4 satisfy the conditions?
    -- 2*d-1 = 11 < 2^4 = 16. ✓
    -- d*(d-1) = 30 < 2^4 = 16. ✗
    -- So d=6, e=4 doesn't satisfy h₃.
    -- Let me try e=5, d=6. 2*d-1 = 11 < 32. ✓. d*(d-1) = 30 < 32. ✓.
    -- d*(d-1)/2 = 15. 2^(e-1)*(2d-1) = 16*11 = 176.
    -- 15 & 176 = 0. OK.
    -- So the condition d*(d-1) < 2^e is crucial.
    -- Since d*(d-1)/2 < 2^(e-1) (because d*(d-1) < 2^e implies d*(d-1)/2 < 2^(e-1)),
    -- all bits of d*(d-1)/2 are at positions < e-1.
    -- And 2^(e-1)*(2d-1) has all bits at positions ≥ e-1.
    -- So they're disjoint!
    have h₁₁ : d * (d - 1) / 2 < 2 ^ (e - 1) := by
      have h₁₂ : d * (d - 1) < 2 ^ e := h₃
      have h₁₃ : d * (d - 1) / 2 < 2 ^ (e - 1) := by
        have h₁₄ : d * (d - 1) / 2 ≤ d * (d - 1) / 2 := le_refl
        have h₁₅ : d * (d - 1) < 2 ^ e := h₃
        have h₁₆ : d * (d - 1) / 2 < 2 ^ (e - 1) := by
          -- Since d*(d-1) < 2^e, we have d*(d-1)/2 < 2^(e-1)
          have h₁₇ : e ≥ 1 := h₁
          have h₁₈ : d * (d - 1) < 2 ^ e := h₃
          have h₁₉ : d * (d - 1) / 2 < 2 ^ (e - 1) := by
            calc
              d * (d - 1) / 2 ≤ d * (d - 1) / 2 := le_refl
              _ < 2 ^ e / 2 := by
                have h₂₀ : d * (d - 1) < 2 ^ e := h₃
                have h₂₁ : d * (d - 1) / 2 < 2 ^ e / 2 := by
                  -- Since d*(d-1) < 2^e, dividing by 2 gives d*(d-1)/2 < 2^(e-1)
                  have h₂₂ : d * (d - 1) / 2 < 2 ^ e / 2 := by
                    omega
                  exact h₂₂
                exact h₂₁
              _ = 2 ^ (e - 1) := by
                have h₂₃ : e ≥ 1 := h₁
                have h₂₄ : 2 ^ e / 2 = 2 ^ (e - 1) := by
                  rw [show e = (e - 1) + 1 by omega]
                  rw [pow_add]
                  <;> simp [Nat.div_pow, Nat.div_mul_cancel_left]
                  <;> ring_nf
                  <;> omega
                rw [h₂₄]
          exact h₁₉
        exact h₁₆
      exact h₁₃
    -- Since d*(d-1)/2 < 2^(e-1), all its bits are at positions < e-1
    -- And 2^(e-1)*(2d-1) has all bits at positions ≥ e-1
    -- So they're disjoint
    have h₁₂ : (2 ^ (e - 1) * (2 * d - 1)) & (d * (d - 1) / 2) = 0 := by
      have h₁₃ : d * (d - 1) / 2 < 2 ^ (e - 1) := h₁₁
      have h₁₄ : (d * (d - 1) / 2) & (2 ^ (e - 1) * (2 * d - 1)) = 0 := by
        -- Since d*(d-1)/2 < 2^(e-1), and 2^(e-1)*(2d-1) is a multiple of 2^(e-1),
        -- all bits of d*(d-1)/2 are below position e-1,
        -- while all bits of 2^(e-1)*(2d-1) are at position ≥ e-1.
        have h₁₅ : 2 ^ (e - 1) ∣ 2 ^ (e - 1) * (2 * d - 1) := by
          use (2 * d - 1)
        have h₁₆ : (d * (d - 1) / 2) & (2 ^ (e - 1) * (2 * d - 1)) = 0 := by
          -- Use the fact that if x < 2^k and 2^k | y, then x & y = 0
          have h₁₇ : d * (d - 1) / 2 < 2 ^ (e - 1) := h₁₃
          have h₁₈ : 2 ^ (e - 1) ∣ 2 ^ (e - 1) * (2 * d - 1) := h₁₅
          -- Prove by contradiction: if x & y ≠ 0, then there's a bit position where both have 1
          -- But all bits of x are below position e-1, and all bits of y are at position ≥ e-1
          have h₁₉ : (d * (d - 1) / 2) & (2 ^ (e - 1) * (2 * d - 1)) = 0 := by
            rw [Nat.bitand_eq_zero_iff]
            intro h₂₀
            have h₂₁ : 2 ^ (e - 1) ∣ (d * (d - 1) / 2) & (2 ^ (e - 1) * (2 * d - 1)) := by
              exact dvd_of_eq h₂₀
            have h₂₂ : (d * (d - 1) / 2) & (2 ^ (e - 1) * (2 * d - 1)) ≤ d * (d - 1) / 2 := by
              apply Nat.bitand_le_right
            have h₂₃ : 2 ^ (e - 1) ≤ (d * (d - 1) / 2) & (2 ^ (e - 1) * (2 * d - 1)) := by
              apply Nat.le_of_dvd
              exact h₂₁
            linarith
          exact h₁₉
        exact h₁₆
      rw [Nat.bitand_comm] at h₁₄
      exact h₁₄.symm
    exact h₁₂
  
  -- Now use popcount_add_disjoint to add up the popcounts
  have h₉ : Nat.popcount (2 ^ (2 * e - 1) + 2 ^ (e - 1) * (2 * d - 1) + d * (d - 1) / 2) =
      Nat.popcount (2 ^ (2 * e - 1)) + Nat.popcount (2 ^ (e - 1) * (2 * d - 1)) + Nat.popcount (d * (d - 1) / 2) := by
    have h₁₀ : Nat.popcount (2 ^ (2 * e - 1) + 2 ^ (e - 1) * (2 * d - 1) + d * (d - 1) / 2) =
        Nat.popcount ((2 ^ (2 * e - 1) + 2 ^ (e - 1) * (2 * d - 1)) + d * (d - 1) / 2) := by rfl
    rw [h₁₀]
    -- First add 2^(2e-1) and 2^(e-1)*(2d-1)
    have h₁₁ : Nat.popcount ((2 ^ (2 * e - 1) + 2 ^ (e - 1) * (2 * d - 1)) + d * (d - 1) / 2) =
        Nat.popcount (2 ^ (2 * e - 1) + 2 ^ (e - 1) * (2 * d - 1)) + Nat.popcount (d * (d - 1) / 2) := by
      have h₁₂ : (2 ^ (2 * e - 1) + 2 ^ (e - 1) * (2 * d - 1)) & (d * (d - 1) / 2) = 0 := by
        -- Since A & C = 0 and B & C = 0, and A & B = 0, we have (A+B) & C = 0
        have h₁₃ : (2 ^ (2 * e - 1)) & (d * (d - 1) / 2) = 0 := h₇
        have h₁₄ : (2 ^ (e - 1) * (2 * d - 1)) & (d * (d - 1) / 2) = 0 := h₈
        have h₁₅ : (2 ^ (2 * e - 1)) & (2 ^ (e - 1) * (2 * d - 1)) = 0 := h₆
        -- (A+B) & C = (A|B) & C = (A&C) | (B&C) = 0 | 0 = 0
        have h₁₆ : 2 ^ (2 * e - 1) + 2 ^ (e - 1) * (2 * d - 1) = 2 ^ (2 * e - 1) | 2 ^ (e - 1) * (2 * d - 1) := by
          have h₁₇ : (2 ^ (2 * e - 1)) & (2 ^ (e - 1) * (2 * d - 1)) = 0 := h₆
          have h₁₈ : 2 ^ (2 * e - 1) + 2 ^ (e - 1) * (2 * d - 1) = 2 ^ (2 * e - 1) | 2 ^ (e - 1) * (2 * d - 1) := by
            have h₁₉ : a + b = a | b := by
              have h₂₀ : (2 ^ (2 * e - 1) : ℕ) & (2 ^ (e - 1) * (2 * d - 1) : ℕ) = 0 := h₆
              have h₂₁ : (2 ^ (2 * e - 1) : ℕ) + (2 ^ (e - 1) * (2 * d - 1) : ℕ) =
                  (2 ^ (2 * e - 1) : ℕ) | (2 ^ (e - 1) * (2 * d - 1) : ℕ) := by
                have h₂₂ : (2 ^ (2 * e - 1) : ℕ) + (2 ^ (e - 1) * (2 * d - 1) : ℕ) =
                    (2 ^ (2 * e - 1) : ℕ) ^ (2 ^ (e - 1) * (2 * d - 1) : ℕ) +
                    (2 ^ (2 * e - 1) : ℕ) & (2 ^ (e - 1) * (2 * d - 1) : ℕ) << 1 := by
                  rw [add_eq_xor_add_bitAnd_shl_one]
                rw [h₂₂]
                rw [h₂₀] at *
                simp [zero_add, bitOr_eq_xor_add_bitAnd]
                <;> ring_nf at * <;> simp_all
              exact h₂₁
            exact h₁₉
          rw [h₁₈]
        rw [h₁₆]
        rw [Nat.bitand_bitOr]
        rw [h₁₃, h₁₄]
        <;> simp [zero_or]
      rw [popcount_add_disjoint h₁₂]
    rw [h₁₁]
    -- Now add 2^(2e-1) and 2^(e-1)*(2d-1)
    have h₁₂ : Nat.popcount (2 ^ (2 * e - 1) + 2 ^ (e - 1) * (2 * d - 1)) =
        Nat.popcount (2 ^ (2 * e - 1)) + Nat.popcount (2 ^ (e - 1) * (2 * d - 1)) := by
      rw [popcount_add_disjoint h₆]
    rw [h₁₂]
    <;> ring_nf
    <;> simp [add_assoc]
  
  rw [h₅, h₉]
  
  -- Compute individual popcounts
  have h₁₀ : Nat.popcount (2 ^ (2 * e - 1)) = 1 := by
    rw [Nat.popcount_pow_two]
    <;> norm_num
  
  have h₁₁ : Nat.popcount (2 ^ (e - 1) * (2 * d - 1)) = Nat.popcount (2 * d - 1) := by
    rw [popcount_mul_pow_two]
  
  have h₁₂ : Nat.popcount (2 * d - 1) = Nat.popcount (d - 1) + 1 := by
    have h₁₃ : d ≥ 1 := by omega
    have h₁₄ : 2 * d - 1 = 2 * (d - 1) + 1 := by
      have h₁₅ : d ≥ 1 := by omega
      omega
    rw [h₁₄]
    have h₁₅ : 2 * (d - 1) % 2 = 0 := by
      omega
    rw [popcount_double_plus_one h₁₅]
  
  have h₁₃ : Nat.popcount (d * (d - 1) / 2) = Nat.popcount (d.choose 2) := by
    have h₁₄ : d * (d - 1) / 2 = d.choose 2 := by
      rw [Nat.choose_two]
      <;> ring_nf
      <;> simp [Nat.mul_sub_left_distrib, Nat.mul_sub_right_distrib]
      <;>
      (try omega) <;>
      (try ring_nf) <;>
      (try norm_num) <;>
      (try linarith)
    rw [h₁₄]
  
  -- Combine everything
  have h₁₄ : Nat.popcount (2 ^ (2 * e - 1)) + Nat.popcount (2 ^ (e - 1) * (2 * d - 1)) + Nat.popcount (d * (d - 1) / 2) =
      1 + (Nat.popcount (d - 1) + 1) + Nat.popcount (d.choose 2) := by
    rw [h₁₀, h₁₁, h₁₂, h₁₃]
    <;> ring_nf
    <;> simp [add_assoc]
  
  have h₁₅ : 1 + (Nat.popcount (d - 1) + 1) + Nat.popcount (d.choose 2) =
      2 + Nat.popcount (d - 1) + Nat.popcount (d.choose 2) := by ring
  
  -- Convert popcount back to digits.count 1
  have h₁₆ : (Nat.digits 2 ((2 ^ e + d).choose 2)).count 1 = Nat.popcount ((2 ^ e + d).choose 2) := by
    rw [Nat.count_ones_digits]
    <;> simp [Nat.popcount_eq_count_ones_digits]
  
  have h₁₇ : (Nat.digits 2 (d - 1)).count 1 = Nat.popcount (d - 1) := by
    rw [Nat.count_ones_digits]
    <;> simp [Nat.popcount_eq_count_ones_digits]
  
  have h₁₈ : (Nat.digits 2 (d.choose 2)).count 1 = Nat.popcount (d.choose 2) := by
    rw [Nat.count_ones_digits]
    <;> simp [Nat.popcount_eq_count_ones_digits]
  
  calc
    (Nat.digits 2 ((2 ^ e + d).choose 2)).count 1 = Nat.popcount ((2 ^ e + d).choose 2) := by rw [h₁₆]
    _ = Nat.popcount (2 ^ (2 * e - 1)) + Nat.popcount (2 ^ (e - 1) * (2 * d - 1)) + Nat.popcount (d * (d - 1) / 2) := by rw [h₉]
    _ = 1 + (Nat.popcount (d - 1) + 1) + Nat.popcount (d.choose 2) := by rw [h₁₄]
    _ = 2 + Nat.popcount (d - 1) + Nat.popcount (d.choose 2) := by rw [h₁₅]
    _ = 2 + (Nat.digits 2 (d - 1)).count 1 + (Nat.digits 2 (d.choose 2)).count 1 := by
      rw [h₁₇, h₁₈]
      <;> ring_nf
      <;> simp [add_assoc]
