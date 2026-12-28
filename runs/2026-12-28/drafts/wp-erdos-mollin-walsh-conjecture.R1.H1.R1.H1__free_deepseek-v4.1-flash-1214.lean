import OMAReductions.R_wp_erdos_mollin_walsh_conjecture_R1_H1_R1

open OMA.R_wp_erdos_mollin_walsh_conjecture_R1_H1_R1 OMA.S_wp_erdos_mollin_walsh_conjecture

theorem OMA.solution : OMA.R_wp_erdos_mollin_walsh_conjecture_R1_H1_R1.H1 := by
  intro d hd hd8 hPell hdya h4a hrs r s hr hs h1 h2 h3
  have h₄ : ¬ Powerful hPell.x.toNat := by
    intro hPow
    have h₅ : 0 < hPell.x.toNat := by
      have h₅₁ : hPell.x.toNat + 1 = s ^ 2 := h2
      have h₅₂ : s ^ 2 ≥ 1 := by nlinarith [sq_pos_of_pos hs]
      omega
    have h₆ : hPell.x.toNat = s ^ 2 - 1 := by
      have h₆₁ : hPell.x.toNat + 1 = s ^ 2 := h2
      have h₆₂ : s ^ 2 ≥ 1 := by nlinarith [sq_pos_of_pos hs]
      omega
    have h₇ : s % 2 = 1 := by
      have h₇₁ : s ^ 2 % 8 = 1 := by
        have h₇₂ : s ^ 2 = d ^ 3 * r ^ 2 + 2 := by linarith
        rw [h₇₂]
        have h₇₃ : d % 8 = 7 := hd8
        have h₇₄ : d ^ 3 % 8 = 7 := by
          norm_num [h₇₃, pow_three, Nat.mul_mod, Nat.add_mod]
        have h₇₅ : r ^ 2 % 8 = 1 := by
          have h₇₅₁ : r ^ 2 % 8 = 0 ∨ r ^ 2 % 8 = 1 ∨ r ^ 2 % 8 = 4 := by
            have h₇₅₂ : r % 8 = 0 ∨ r % 8 = 1 ∨ r % 8 = 2 ∨ r % 8 = 3 ∨ r % 8 = 4 ∨ r % 8 = 5 ∨ r % 8 = 6 ∨ r % 8 = 7 := by omega
            rcases h₇₅₂ with (h₇₅₂ | h₇₅₂ | h₇₅₂ | h₇₅₂ | h₇₅₂ | h₇₅₂ | h₇₅₂ | h₇₅₂) <;>
              (try { simp [h₇₅₂, pow_two, Nat.mul_mod] <;> omega }) <;>
              (try { norm_num [h₇₅₂, pow_two, Nat.mul_mod] <;> omega })
          rcases h₇₅₁ with (h₇₅₁ | h₇₅₁ | h₇₅₁) <;>
            (try { omega }) <;>
            (try {
              have h₇₅₃ : (d ^ 3 * r ^ 2 + 2) % 8 = (7 * (r ^ 2 % 8) + 2) % 8 := by
                simp [h₇₄, Nat.mul_mod, pow_three]
                <;> norm_num
                <;> omega
              omega
            })
        have h₇₆ : (d ^ 3 * r ^ 2 + 2) % 8 = (7 * (r ^ 2 % 8) + 2) % 8 := by
          simp [h₇₄, Nat.mul_mod, pow_three]
          <;> norm_num
          <;> omega
        have h₇₇ : (7 * (r ^ 2 % 8) + 2) % 8 = (7 * 1 + 2) % 8 := by
          rw [h₇₅]
          <;> norm_num
        omega
      have h₇₈ : s % 2 = 1 := by
        by_contra h
        have h₇₉ : s % 2 = 0 := by omega
        have h₈₀ : s ^ 2 % 8 = 0 ∨ s ^ 2 % 8 = 4 := by
          have h₈₁ : s % 8 = 0 ∨ s % 8 = 2 ∨ s % 8 = 4 ∨ s % 8 = 6 := by omega
          rcases h₈₁ with (h₈₁ | h₈₁ | h₈₁ | h₈₁) <;>
            (try { simp [h₈₁, pow_two, Nat.mul_mod] <;> omega }) <;>
            (try { norm_num [h₈₁, pow_two, Nat.mul_mod] <;> omega })
        rcases h₈₀ with (h₈₀ | h₈₀) <;>
          (try { omega }) <;>
          (try { norm_num at h₇₁ ⊢ <;> omega })
      exact h₇₈
    have h₈ : 4 ∣ hPell.x.toNat := by
      have h₈₁ : 2 ∣ hPell.x.toNat := by
        have h₈₂ : hPell.x.toNat = s ^ 2 - 1 := h₆
        have h₈₃ : s ^ 2 % 2 = 1 := by
          have h₈₄ : s % 2 = 1 := h₇
          have h₈₅ : s ^ 2 % 2 = 1 := by
            norm_num [pow_two, Nat.mul_mod, h₈₄]
          exact h₈₅
        omega
      have h₈₆ : Powerful hPell.x.toNat := hPow
      have h₈₇ : 2 ∈ hPell.x.toNat.primeFactors := by
        have h₈₇₁ : Nat.Prime 2 := by norm_num
        have h₈₇₂ : 2 ∣ hPell.x.toNat := h₈₁
        have h₈₇₃ : hPell.x.toNat ≠ 1 := by
          have h₈₇₄ : hPell.x.toNat = s ^ 2 - 1 := h₆
          have h₈₇₅ : s ^ 2 ≥ 1 := by nlinarith [sq_pos_of_pos hs]
          have h₈₇₆ : s ^ 2 - 1 ≥ 0 := by omega
          have h₈₇₇ : hPell.x.toNat = s ^ 2 - 1 := h₆
          have h₈₇₈ : s ^ 2 - 1 ≠ 1 := by
            by_contra h₈₇₉
            have h₈₈₀ : s ^ 2 - 1 = 1 := h₈₇₉
            have h₈₈₁ : s ^ 2 = 2 := by omega
            have h₈₈₂ : s = 1 := by
              have h₈₈₃ : s ^ 2 = 2 := h₈₈₁
              have h₈₈₄ : s = 1 ∨ s = 2 := by
                interval_cases s <;> norm_num at h₈₈₃ ⊢ <;> omega
              rcases h₈₈₄ with (h₈₈₄ | h₈₈₄) <;> omega
            omega
          omega
        -- Use the fact that if a prime p divides n, then p is in n.primeFactors
        have h₈₇₉ : 2 ∈ hPell.x.toNat.primeFactors := by
          have h₈₈₀ : 2 ∣ hPell.x.toNat := h₈₁
          have h₈₈₁ : hPell.x.toNat ≠ 1 := h₈₇₃
          have h₈₈₂ : 2 ∈ hPell.x.toNat.primeFactors := by
            -- Use the property that prime factors of n are exactly the primes dividing n
            have h₈₈₃ : 2 ∈ hPell.x.toNat.primeFactors := by
              rw [Nat.mem_primeFactors_iff]
              <;> simp_all [Nat.Prime.two]
              <;> norm_num
              <;> aesop
            exact h₈₈₃
          exact h₈₈₂
        exact h₈₇₉
      have h₈₈ : 2 ^ 2 ∣ hPell.x.toNat := h₈₆ 2 h₈₇
      norm_num at h₈₈
      omega
    have h₉ : hPell.x.toNat % 8 = 0 := by
      have h₉₁ : 4 ∣ hPell.x.toNat := h₈
      have h₉₂ : hPell.x.toNat = s ^ 2 - 1 := h₆
      have h₉₃ : s % 2 = 1 := h₇
      have h₉₄ : s ^ 2 % 8 = 1 := by
        have h₉₅ : s % 2 = 1 := h₇
        have h₉₆ : s ^ 2 % 8 = 1 := by
          have h₉₇ : s % 8 = 1 ∨ s % 8 = 3 ∨ s % 8 = 5 ∨ s % 8 = 7 := by omega
          rcases h₉₇ with (h₉₇ | h₉₇ | h₉₇ | h₉₇) <;>
            (try { simp [h₉₇, pow_two, Nat.mul_mod] <;> omega }) <;>
            (try { norm_num [h₉₇, pow_two, Nat.mul_mod] <;> omega })
        exact h₉₆
      have h₉₈ : hPell.x.toNat % 8 = 0 := by
        have h₉₉ : hPell.x.toNat = s ^ 2 - 1 := h₆
        rw [h₉₉]
        have h₁₀₀ : s ^ 2 % 8 = 1 := h₉₄
        have h₁₀₁ : s ^ 2 ≥ 1 := by nlinarith [sq_pos_of_pos hs]
        omega
      exact h₉₈
    have h₁₀ : hPell.x.toNat - 1 = d ^ 3 * r ^ 2 := h1
    have h₁₁ : (hPell.x.toNat - 1) % 8 = 7 := by
      have h₁₁₁ : d % 8 = 7 := hd8
      have h₁₁₂ : d ^ 3 % 8 = 7 := by
        norm_num [h₁₁₁, pow_three, Nat.mul_mod, Nat.add_mod]
      have h₁₁₃ : r ^ 2 % 8 = 1 := by
        have h₁₁₄ : r ^ 2 % 8 = 0 ∨ r ^ 2 % 8 = 1 ∨ r ^ 2 % 8 = 4 := by
          have h₁₁₅ : r % 8 = 0 ∨ r % 8 = 1 ∨ r % 8 = 2 ∨ r % 8 = 3 ∨ r % 8 = 4 ∨ r % 8 = 5 ∨ r % 8 = 6 ∨ r % 8 = 7 := by omega
          rcases h₁₁₅ with (h₁₁₅ | h₁₁₅ | h₁₁₅ | h₁₁₅ | h₁₁₅ | h₁₁₅ | h₁₁₅ | h₁₁₅) <;>
            (try { simp [h₁₁₅, pow_two, Nat.mul_mod] <;> omega }) <;>
            (try { norm_num [h₁₁₅, pow_two, Nat.mul_mod] <;> omega })
        rcases h₁₁₄ with (h₁₁₄ | h₁₁₄ | h₁₁₄) <;>
          (try { omega }) <;>
          (try {
            have h₁₁₆ : (d ^ 3 * r ^ 2 + 2) % 8 = (7 * (r ^ 2 % 8) + 2) % 8 := by
              simp [h₁₁₂, Nat.mul_mod, pow_three]
              <;> norm_num
              <;> omega
            have h₁₁₇ : s ^ 2 % 8 = 1 := h₉₄
            have h₁₁₈ : s ^ 2 = d ^ 3 * r ^ 2 + 2 := by linarith
            rw [h₁₁₈] at h₁₁₇
            omega
          })
      have h₁₁₉ : (d ^ 3 * r ^ 2) % 8 = 7 := by
        have h₁₂₀ : (d ^ 3 * r ^ 2 + 2) % 8 = (7 * (r ^ 2 % 8) + 2) % 8 := by
          simp [h₁₁₂, Nat.mul_mod, pow_three]
          <;> norm_num
          <;> omega
        have h₁₂₁ : s ^ 2 % 8 = 1 := h₉₄
        have h₁₂₂ : s ^ 2 = d ^ 3 * r ^ 2 + 2 := by linarith
        rw [h₁₂₂] at h₁₂₁
        omega
      have h₁₂₃ : (hPell.x.toNat - 1) % 8 = 7 := by
        have h₁₂₄ : hPell.x.toNat - 1 = d ^ 3 * r ^ 2 := h₁₀
        rw [h₁₂₄]
        omega
      exact h₁₂₃
    have h₁₂ : hPell.x.toNat % 8 = 0 := h₉
    have h₁₃ : (hPell.x.toNat - 1) % 8 = 7 := h₁₁
    omega
  exact h₄
