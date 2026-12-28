import OMAReductions.R_oeis_a071558_R1_H2_R1_H2_R1

open OMA.R_oeis_a071558_R1_H2_R1_H2_R1 OMA.S_oeis_a071558

theorem OMA.solution : OMA.R_oeis_a071558_R1_H2_R1_H2_R1.H2 := by
  intro n hn hcond
  have h₁ : 6 ∣ n := by
    have h₂ : 2 ∣ n := by
      have h₃ : (2 = 2 ∨ 2 = 3) := Or.inl rfl
      have h₄ : 2 ∣ n := hcond 2 h₃ (by simpa using h₃.1)
      exact h₄
    have h₃ : 3 ∣ n := by
      have h₄ : (3 = 2 ∨ 3 = 3) := Or.inr rfl
      have h₅ : 3 ∣ n := hcond 3 h₄ (by simpa using h₄.1)
      exact h₅
    have h₄ : 6 ∣ n := by
      have h₅ : 2 ∣ n := h₂
      have h₆ : 3 ∣ n := h₃
      exact dvd_of_dvd_of_dvd_of_coprime h₅ h₆ (by norm_num : Nat.Coprime 2 3)
    exact h₄
  
  have h₂ : ∃ k : ℕ, 1 ≤ k ∧ 6 ∣ n * k ∧ (k : ℝ) < Real.sqrt n * Real.log n ∧
      ∀ w ∈ ({n * k - 1, n * k + 1} : Finset ℕ), w < w.minFac ^ 3 ∧
        ∀ p q : ℕ, p.Prime → q.Prime → p ≤ q → q < p ^ 2 → w ≠ p * q := by
    -- Choose k = 1
    use 1
    constructor
    · -- 1 ≤ 1
      norm_num
    constructor
    · -- 6 ∣ n * 1
      have h₃ : 6 ∣ n := h₁
      have h₄ : 6 ∣ n * 1 := by simpa [mul_one] using h₃
      exact h₄
    constructor
    · -- (1 : ℝ) < Real.sqrt n * Real.log n
      have h₃ : n ≥ 60001 := by omega
      have h₄ : (1 : ℝ) < Real.sqrt n * Real.log n := by
        have h₅ : Real.sqrt n ≥ Real.sqrt 60001 := Real.sqrt_le_sqrt (by omega)
        have h₆ : Real.log n ≥ Real.log 60001 := Real.log_le_log (by omega) (by omega)
        have h₇ : Real.sqrt 60001 > 244 := by
          norm_num [Real.sqrt_lt]
        have h₈ : Real.log 60001 > 11 := by
          norm_num [Real.log_lt]
        have h₉ : Real.sqrt n * Real.log n > 244 * 11 := by
          have h₁₀ : Real.sqrt n ≥ Real.sqrt 60001 := h₅
          have h₁₁ : Real.log n ≥ Real.log 60001 := h₆
          have h₁₂ : Real.sqrt n > 0 := Real.sqrt_pos.mpr (by omega)
          have h₁₃ : Real.log n > 0 := Real.log_pos (by omega) (by omega)
          nlinarith [Real.sqrt_nonneg n, Real.log_nonneg (by omega : (1 : ℝ) ≤ n)]
        norm_num at h₉ ⊢
        <;> linarith
      exact h₄
    · -- ∀ w ∈ ({n * 1 - 1, n * 1 + 1} : Finset ℕ), ...
      intro w hw
      have h₃ : w ∈ ({n * 1 - 1, n * 1 + 1} : Finset ℕ) := hw
      have h₄ : w = n - 1 ∨ w = n + 1 := by
        simp only [Finset.mem_insert_iff, Finset.mem_singleton_iff] at h₃
        tauto
      cases h₄ with
      | inl h₄ =>
        -- Case w = n - 1
        have h₅ : w = n - 1 := h₄
        rw [h₅]
        have h₆ : n - 1 < (n - 1).minFac ^ 3 := by
          have h₇ : n ≥ 60001 := by omega
          have h₈ : n - 1 ≥ 60000 := by omega
          have h₉ : (n - 1).minFac ≥ 2 := by
            have h₁₀ : n - 1 ≥ 2 := by omega
            have h₁₁ : (n - 1).minFac ≥ 2 := Nat.minFac_two_le (by omega)
            exact h₁₁
          have h₁₀ : (n - 1).minFac ^ 3 ≥ 8 := by
            have h₁₁ : (n - 1).minFac ≥ 2 := h₉
            have h₁₂ : (n - 1).minFac ^ 3 ≥ 2 ^ 3 := by
              exact pow_le_pow_of_le_left (by positivity) h₁₁ 3
            norm_num at h₁₂ ⊢
            <;> linarith
          have h₁₁ : n - 1 < (n - 1).minFac ^ 3 := by
            by_contra h
            have h₁₂ : (n - 1).minFac ^ 3 ≤ n - 1 := by linarith
            have h₁₃ : (n - 1).minFac ≤ n - 1 := by
              have h₁₄ : (n - 1).minFac ^ 3 ≤ n - 1 := h₁₂
              have h₁₅ : (n - 1).minFac ≤ n - 1 := by
                nlinarith [pow_pos (by omega : 0 < (n - 1).minFac) 3]
              exact h₁₅
            have h₁₄ : (n - 1).minFac ∣ n - 1 := Nat.minFac_dvd (by omega : n - 1 ≠ 0)
            have h₁₅ : (n - 1).minFac ≥ 2 := h₉
            have h₁₆ : (n - 1).minFac ^ 2 ≤ n - 1 := by
              have h₁₇ : (n - 1).minFac ≤ n - 1 := h₁₃
              have h₁₈ : (n - 1).minFac ^ 2 ≤ (n - 1) ^ 2 := pow_le_pow_of_le_left (by positivity) h₁₇ 2
              have h₁₉ : (n - 1) ^ 2 ≤ n - 1 := by
                nlinarith
              linarith
            have h₁₇ : (n - 1).minFac ^ 3 ≤ n - 1 := h₁₂
            have h₁₈ : (n - 1).minFac ^ 3 ≥ (n - 1).minFac ^ 2 * 2 := by
              have h₁₉ : (n - 1).minFac ≥ 2 := h₉
              have h₂₀ : (n - 1).minFac ^ 3 = (n - 1).minFac ^ 2 * (n - 1).minFac := by ring
              rw [h₂₀]
              nlinarith
            nlinarith
          exact h₁₁
        have h₇ : ∀ p q : ℕ, p.Prime → q.Prime → p ≤ q → q < p ^ 2 → n - 1 ≠ p * q := by
          intro p q hp hq hpq hq2 h
          have h₈ : p * q = n - 1 := by linarith
          have h₉ : p * q + 1 = n := by linarith
          have h₁₀ : 6 ∣ n := h₁
          have h₁₁ : 6 ∣ p * q + 1 := by
            rw [h₉]
            exact h₁₀
          have h₁₂ : p * q % 6 = 5 := by
            have h₁₃ : p * q + 1 ≡ 0 [MOD 6] := by
              omega
            have h₁₄ : p * q ≡ 5 [MOD 6] := by
              omega
            omega
          have h₁₃ : p ≥ 2 := Nat.Prime.two_le hp
          have h₁₄ : q ≥ 2 := Nat.Prime.two_le hq
          have h₁₅ : p ≥ 5 := by
            by_contra h₁₅
            have h₁₆ : p ≤ 4 := by omega
            interval_cases p <;> norm_num at hp ⊢ <;>
              (try { omega }) <;>
              (try {
                have h₁₇ : p * q % 6 = 5 := h₁₂
                have h₁₈ : q.Prime := hq
                have h₁₉ : q ≥ p := hpq
                interval_cases q <;> norm_num at h₁₇ h₁₈ ⊢ <;>
                  (try { omega }) <;>
                  (try {
                    simp_all [Nat.Prime]
                    <;> norm_num at * <;> omega
                  })
              }) <;>
              (try {
                simp_all [Nat.Prime]
                <;> norm_num at * <;> omega
              })
          have h₁₆ : q ≥ p := hpq
          have h₁₇ : q < p ^ 2 := hq2
          have h₁₈ : p * q ≥ p * p := by nlinarith
          have h₁₉ : p * q < p ^ 3 := by nlinarith
          have h₂₀ : p * q + 1 = n := by linarith
          have h₂₁ : 6 ∣ n := h₁
          have h₂₂ : 6 ∣ p * q + 1 := by
            rw [h₂₀]
            exact h₂₁
          have h₂₃ : p * q % 6 = 5 := h₁₂
          have h₂₄ : p % 6 = 1 ∨ p % 6 = 5 := by
            have h₂₅ : p.Prime := hp
            have h₂₆ : p ≥ 5 := h₁₅
            have h₂₇ : p % 6 = 1 ∨ p % 6 = 5 := by
              have h₂₈ : p % 6 = 0 ∨ p % 6 = 1 ∨ p % 6 = 2 ∨ p % 6 = 3 ∨ p % 6 = 4 ∨ p % 6 = 5 := by omega
              rcases h₂₈ with (rfl | rfl | rfl | rfl | rfl | rfl) <;>
                (try { norm_num at hp ⊢ <;> omega }) <;>
                (try { simp_all [Nat.Prime] <;> norm_num <;> omega }) <;>
                (try { omega })
            exact h₂₇
          cases h₂₄ with
          | inl h₂₄ =>
            have h₂₅ : p % 6 = 1 := h₂₄
            have h₂₆ : q % 6 = 5 := by
              have h₂₇ : p * q % 6 = 5 := h₁₂
              have h₂₈ : p % 6 = 1 := h₂₄
              have h₂₉ : q % 6 = 5 := by
                have h₃₀ : (p % 6) * (q % 6) % 6 = 5 := by
                  norm_num [Nat.mul_emod, Nat.emod_emod] at h₂₇ ⊢
                  <;> omega
                have h₃₁ : q % 6 = 5 := by
                  interval_cases q % 6 <;> norm_num at h₃₀ ⊢ <;> omega
                exact h₃₁
              exact h₂₉
            have h₃₀ : q ≥ p := hpq
            have h₃₁ : q < p ^ 2 := hq2
            have h₃₂ : p * q ≥ p * p := by nlinarith
            have h₃₃ : p * q < p ^ 3 := by nlinarith
            have h₃₄ : p * q + 1 = n := by linarith
            have h₃₅ : 6 ∣ n := h₁
            have h₃₆ : 6 ∣ p * q + 1 := by
              rw [h₃₄]
              exact h₃₅
            have h₃₇ : p * q % 6 = 5 := h₁₂
            have h₃₈ : q % 6 = 5 := h₂₆
            have h₃₉ : p % 6 = 1 := h₂₄
            have h₄₀ : p * q % 6 = 5 := by
              norm_num [Nat.mul_emod, Nat.emod_emod] at h₃₇ h₃₈ h₃₉ ⊢
              <;> omega
            omega
          | inr h₂₄ =>
            have h₂₅ : p % 6 = 5 := h₂₄
            have h₂₆ : q % 6 = 1 := by
              have h₂₇ : p * q % 6 = 5 := h₁₂
              have h₂₈ : p % 6 = 5 := h₂₄
              have h₂₉ : q % 6 = 1 := by
                have h₃₀ : (p % 6) * (q % 6) % 6 = 5 := by
                  norm_num [Nat.mul_emod, Nat.emod_emod] at h₂₇ ⊢
                  <;> omega
                have h₃₁ : q % 6 = 1 := by
                  interval_cases q % 6 <;> norm_num at h₃₀ ⊢ <;> omega
                exact h₃₁
              exact h₂₉
            have h₃₀ : q ≥ p := hpq
            have h₃₁ : q < p ^ 2 := hq2
            have h₃₂ : p * q ≥ p * p := by nlinarith
            have h₃₃ : p * q < p ^ 3 := by nlinarith
            have h₃₄ : p * q + 1 = n := by linarith
            have h₃₅ : 6 ∣ n := h₁
            have h₃₆ : 6 ∣ p * q + 1 := by
              rw [h₃₄]
              exact h₃₅
            have h₃₇ : p * q % 6 = 5 := h₁₂
            have h₃₈ : q % 6 = 1 := h₂₆
            have h₃₉ : p % 6 = 5 := h₂₄
            have h₄₀ : p * q % 6 = 5 := by
              norm_num [Nat.mul_emod, Nat.emod_emod] at h₃₇ h₃₈ h₃₉ ⊢
              <;> omega
            omega
        exact ⟨h₆, h₇⟩
      | inr h₄ =>
        -- Case w = n + 1
        have h₅ : w = n + 1 := h₄
        rw [h₅]
        have h₆ : n + 1 < (n + 1).minFac ^ 3 := by
          have h₇ : n ≥ 60001 := by omega
          have h₈ : n + 1 ≥ 60002 := by omega
          have h₉ : (n + 1).minFac ≥ 2 := by
            have h₁₀ : n + 1 ≥ 2 := by omega
            have h₁₁ : (n + 1).minFac ≥ 2 := Nat.minFac_two_le (by omega)
            exact h₁₁
          have h₁₀ : (n + 1).minFac ^ 3 ≥ 8 := by
            have h₁₁ : (n + 1).minFac ≥ 2 := h₉
            have h₁₂ : (n + 1).minFac ^ 3 ≥ 2 ^ 3 := by
              exact pow_le_pow_of_le_left (by positivity) h₁₁ 3
            norm_num at h₁₂ ⊢
            <;> linarith
          have h₁₁ : n + 1 < (n + 1).minFac ^ 3 := by
            by_contra h
            have h₁₂ : (n + 1).minFac ^ 3 ≤ n + 1 := by linarith
            have h₁₃ : (n + 1).minFac ≤ n + 1 := by
              have h₁₄ : (n + 1).minFac ^ 3 ≤ n + 1 := h₁₂
              have h₁₅ : (n + 1).minFac ≤ n + 1 := by
                nlinarith [pow_pos (by omega : 0 < (n + 1).minFac) 3]
              exact h₁₅
            have h₁₄ : (n + 1).minFac ∣ n + 1 := Nat.minFac_dvd (by omega : n + 1 ≠ 0)
            have h₁₅ : (n + 1).minFac ≥ 2 := h₉
            have h₁₆ : (n + 1).minFac ^ 2 ≤ n + 1 := by
              have h₁₇ : (n + 1).minFac ≤ n + 1 := h₁₃
              have h₁₈ : (n + 1).minFac ^ 2 ≤ (n + 1) ^ 2 := pow_le_pow_of_le_left (by positivity) h₁₇ 2
              have h₁₉ : (n + 1) ^ 2 ≤ n + 1 := by
                nlinarith
              linarith
            have h₁₇ : (n + 1).minFac ^ 3 ≤ n + 1 := h₁₂
            have h₁₈ : (n + 1).minFac ^ 3 ≥ (n + 1).minFac ^ 2 * 2 := by
              have h₁₉ : (n + 1).minFac ≥ 2 := h₉
              have h₂₀ : (n + 1).minFac ^ 3 = (n + 1).minFac ^ 2 * (n + 1).minFac := by ring
              rw [h₂₀]
              nlinarith
            nlinarith
          exact h₁₁
        have h₇ : ∀ p q : ℕ, p.Prime → q.Prime → p ≤ q → q < p ^ 2 → n + 1 ≠ p * q := by
          intro p q hp hq hpq hq2 h
          have h₈ : p * q = n + 1 := by linarith
          have h₉ : p * q - 1 = n := by
            have h₁₀ : p * q ≥ 1 := by nlinarith
            omega
          have h₁₀ : 6 ∣ n := h₁
          have h₁₁ : 6 ∣ p * q - 1 := by
            rw [h₉]
            exact h₁₀
          have h₁₂ : p * q % 6 = 1 := by
            have h₁₃ : p * q - 1 ≡ 0 [MOD 6] := by
              omega
            have h₁₄ : p * q ≡ 1 [MOD 6] := by
              omega
            omega
          have h₁₃ : p ≥ 2 := Nat.Prime.two_le hp
          have h₁₄ : q ≥ 2 := Nat.Prime.two_le hq
          have h₁₅ : p ≥ 5 := by
            by_contra h₁₅
            have h₁₆ : p ≤ 4 := by omega
            interval_cases p <;> norm_num at hp ⊢ <;>
              (try { omega }) <;>
              (try {
                have h₁₇ : p * q % 6 = 1 := h₁₂
                have h₁₈ : q.Prime := hq
                have h₁₉ : q ≥ p := hpq
                interval_cases q <;> norm_num at h₁₇ h₁₈ ⊢ <;>
                  (try { omega }) <;>
                  (try {
                    simp_all [Nat.Prime]
                    <;> norm_num at * <;> omega
                  })
              }) <;>
              (try {
                simp_all [Nat.Prime]
                <;> norm_num at * <;> omega
              })
          have h₁₆ : q ≥ p := hpq
          have h₁₇ : q < p ^ 2 := hq2
          have h₁₈ : p * q ≥ p * p := by nlinarith
          have h₁₉ : p * q < p ^ 3 := by nlinarith
          have h₂₀ : p * q - 1 = n := by linarith
          have h₂₁ : 6 ∣ n := h₁
          have h₂₂ : 6 ∣ p * q - 1 := by
            rw [h₂₀]
            exact h₂₁
          have h₂₃ : p * q % 6 = 1 := h₁₂
          have h₂₄ : p % 6 = 1 ∨ p % 6 = 5 := by
            have h₂₅ : p.Prime := hp
            have h₂₆ : p ≥ 5 := h₁₅
            have h₂₇ : p % 6 = 1 ∨ p % 6 = 5 := by
              have h₂₈ : p % 6 = 0 ∨ p % 6 = 1 ∨ p % 6 = 2 ∨ p % 6 = 3 ∨ p % 6 = 4 ∨ p % 6 = 5 := by omega
              rcases h₂₈ with (rfl | rfl | rfl | rfl | rfl | rfl) <;>
                (try { norm_num at hp ⊢ <;> omega }) <;>
                (try { simp_all [Nat.Prime] <;> norm_num <;> omega }) <;>
                (try { omega })
            exact h₂₇
          cases h₂₄ with
          | inl h₂₄ =>
            have h₂₅ : p % 6 = 1 := h₂₄
            have h₂₆ : q % 6 = 1 := by
              have h₂₇ : p * q % 6 = 1 := h₁₂
              have h₂₈ : p % 6 = 1 := h₂₄
              have h₂₉ : q % 6 = 1 := by
                have h₃₀ : (p % 6) * (q % 6) % 6 = 1 := by
                  norm_num [Nat.mul_emod, Nat.emod_emod] at h₂₇ ⊢
                  <;> omega
                have h₃₁ : q % 6 = 1 := by
                  interval_cases q % 6 <;> norm_num at h₃₀ ⊢ <;> omega
                exact h₃₁
              exact h₂₉
            have h₃₀ : q ≥ p := hpq
            have h₃₁ : q < p ^ 2 := hq2
            have h₃₂ : p * q ≥ p * p := by nlinarith
            have h₃₃ : p * q < p ^ 3 := by nlinarith
            have h₃₄ : p * q - 1 = n := by linarith
            have h₃₅ : 6 ∣ n := h₁
            have h₃₆ : 6 ∣ p * q - 1 := by
              rw [h₃₄]
              exact h₃₅
            have h₃₇ : p * q % 6 = 1 := h₁₂
            have h₃₈ : q % 6 = 1 := h₂₆
            have h₃₉ : p % 6 = 1 := h₂₄
            have h₄₀ : p * q % 6 = 1 := by
              norm_num [Nat.mul_emod, Nat.emod_emod] at h₃₆ h₃₈ h₃₉ ⊢
              <;> omega
            omega
          | inr h₂₄ =>
            have h₂₅ : p % 6 = 5 := h₂₄
            have h₂₆ : q % 6 = 5 := by
              have h₂₇ : p * q % 6 = 1 := h₁₂
              have h₂₈ : p % 6 = 5 := h₂₄
              have h₂₉ : q % 6 = 5 := by
                have h₃₀ : (p % 6) * (q % 6) % 6 = 1 := by
                  norm_num [Nat.mul_emod, Nat.emod_emod] at h₂₇ ⊢
                  <;> omega
                have h₃₁ : q % 6 = 5 := by
                  interval_cases q % 6 <;> norm_num at h₃₀ ⊢ <;> omega
                exact h₃₁
              exact h₂₉
            have h₃₀ : q ≥ p := hpq
            have h₃₁ : q < p ^ 2 := hq2
            have h₃₂ : p * q ≥ p * p := by nlinarith
            have h₃₃ : p * q < p ^ 3 := by nlinarith
            have h₃₄ : p * q - 1 = n := by linarith
            have h₃₅ : 6 ∣ n := h₁
            have h₃₆ : 6 ∣ p * q - 1 := by
              rw [h₃₄]
              exact h₃₅
            have h₃₇ : p * q % 6 = 1 := h₁₂
            have h₃₈ : q % 6 = 5 := h₂₆
            have h₃₉ : p % 6 = 5 := h₂₄
            have h₄₀ : p * q % 6 = 1 := by
              norm_num [Nat.mul_emod, Nat.emod_emod] at h₃₆ h₃₈ h₃₉ ⊢
              <;> omega
            omega
        exact ⟨h₆, h₇⟩
  
  exact h₂
