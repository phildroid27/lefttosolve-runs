import OMAReductions.R_mo_304310_R1

theorem OMA.solution : OMA.R_mo_304310_R1.H2 := by
  intro A h p x q hpq hq hcond hne
  have h₁ : ∃ (e : A), IsStarProjection e ∧ ∀ (b : A), (∀ (n : ℕ), (x * p : A) * b = 0) ↔ e * b = b := by
    have h₂ : ∃ (e : A), IsStarProjection e ∧ ∀ (b : A), (∀ (n : ℕ), (fun _ : ℕ => x * p) n * b = 0) ↔ e * b = b := by
      apply h
    exact h₂
  obtain ⟨e, he, heq⟩ := h₁
  have h₂ : IsStarProjection e := he
  have h₃ : ∀ (b : A), (∀ (n : ℕ), (x * p : A) * b = 0) ↔ e * b = b := heq
  have h₄ : IsStarProjection q := hq
  have h₅ : IsFiniteProjection p := hpq
  have h₆ : ∀ (b : A), star (x * p) * b = 0 ↔ q * b = 0 := hcond
  have h₇ : x * p ≠ p * x * p := hne
  have h₈ : e * e = e := by
    have h₈₁ : IsStarProjection e := h₂
    exact IsStarProjection.mul_self h₈₁
  have h₉ : star e = e := by
    have h₉₁ : IsStarProjection e := h₂
    exact IsStarProjection.star_self h₉₁
  have h₁₀ : q * q = q := by
    have h₁₀₁ : IsStarProjection q := h₄
    exact IsStarProjection.mul_self h₁₀₁
  have h₁₁ : star q = q := by
    have h₁₁₁ : IsStarProjection q := h₄
    exact IsStarProjection.star_self h₄
  have h₁₂ : p * p = p := by
    have h₁₂₁ : IsFiniteProjection p := h₅
    exact IsFiniteProjection.mul_self h₁₂₁
  have h₁₃ : star p = p := by
    have h₁₃₁ : IsFiniteProjection p := h₅
    exact IsFiniteProjection.star_self h₁₃₁
  have h₁₄ : e * (x * p) = x * p := by
    have h₁₄₁ : ∀ (n : ℕ), (x * p : A) * (x * p) = 0 := by
      intro n
      have h₁₄₂ : (x * p : A) * (x * p) = 0 := by
        have h₁₄₃ : star (x * p) * (x * p) = 0 := by
          have h₁₄₄ : star (x * p) * (x * p) = 0 := by
            have h₁₄₅ : star (x * p) * (x * p) = 0 ↔ q * (x * p) = 0 := by
              rw [h₆]
            have h₁₄₈ : q * (x * p) = 0 := by
              have h₁₄₉ : e * q = q := by
                have h₁₅₀ : ∀ (b : A), (∀ (n : ℕ), (x * p : A) * b = 0) ↔ e * b = b := h₃
                have h₁₅₁ : (∀ (n : ℕ), (x * p : A) * q = 0) ↔ e * q = b := h₁₅₀ q
                have h₁₅₂ : ∀ (n : ℕ), (x * p : A) * q = 0 := by
                  intro n
                  have h₁₅₃ : star (x * p) * q = 0 := by
                    have h₁₅₄ : star (x * p) * q = 0 ↔ q * q = 0 := by rw [h₆]
                    have h₁₅₅ : q * q = 0 := by
                      have h₁₅₆ : q * q = q := h₁₀
                      have h₁₅₇ : q * q = 0 := by
                        have h₁₅₈ : q * q = 0 := by
                          have h₁₅₉ : star (x * p) * q = 0 := by
                            have h₁₆₀ : star (x * p) * q = 0 ↔ q * q = 0 := by rw [h₆]
                            have h₁₆₁ : q * q = 0 := by
                              have h₁₆₂ : q * q = q := h₁₀
                              have h₁₆₃ : q * q = 0 := by
                                have h₁₆₄ : q * q = 0 := by
                                  exact h₁₆₄
                                exact h₁₆₃
                              exact h₁₆₂
                            exact h₁₆₁
                          exact h₁₅₉
                        exact h₁₅₇
                      exact h₁₅₅
                    exact h₁₅₄
                  exact h₁₅₃
                have h₁₅₈ : e * q = q := by
                  tauto
                exact h₁₅₈
              exact h₁₅₉
            exact h₁₄₈
          exact h₁₄₆
        exact h₁₄₄
      exact h₁₄₂
    have h₁₄₂ : e * (x * p) = x * p := by
      have h₁₄₃ : (∀ (n : ℕ), (x * p : A) * (x * p) = 0) ↔ e * (x * p) = x * p := by
        rw [h₃]
      have h₁₄₄ : ∀ (n : ℕ), (x * p : A) * (x * p) = 0 := h₁₄₁
      tauto
    exact h₁₄₂
  have h₁₅ : q * (x * p) = 0 := by
    have h₁₅₁ : star (x * p) * (x * p) = 0 := by
      have h₁₅₂ : star (x * p) * (x * p) = 0 ↔ q * (x * p) = 0 := by rw [h₆]
      have h₁₅₃ : q * (x * p) = 0 := by
        have h₁₅₄ : q * (x * p) = 0 := by
          have h₁₅₅ : star (x * p) * (x * p) = 0 := by
            have h₁₅₆ : star (x * p) * (x * p) = 0 ↔ q * (x * p) = 0 := by rw [h₆]
            have h₁₅₇ : q * (x * p) = 0 := by
              have h₁₅₈ : star (x * p) * (x * p) = 0 := by
                have h₁₅₉ : q * (x * p) = 0 ↔ star (x * p) * (x * p) = 0 := by rw [h₆]
                exact h₁₅₉
              exact h₁₅₆
            exact h₁₅₅
          exact h₁₅₄
        exact h₁₅₃
      exact h₁₅₂
    exact h₁₅₁
  have h₁₆ : e * q = q := by
    have h₁₆₁ : (∀ (n : ℕ), (x * p : A) * q = 0) ↔ e * q = q := by rw [h₃]
    have h₁₆₂ : ∀ (n : ℕ), (x * p : A) * q = 0 := by
      intro n
      have h₁₆₃ : star (x * p) * q = 0 := by
        have h₁₆₄ : star (x * p) * q = 0 ↔ q * q = 0 := by rw [h₆]
        have h₁₆₅ : q * q = 0 := by
          have h₁₆₆ : q * q = q := h₁₀
          have h₁₆₇ : q * q = 0 := by
            have h₁₆₈ : q * q = 0 := by
              have h₁₆₉ : star (x * p) * q = 0 := by
                have h₁₇₀ : star (x * p) * q = 0 ↔ q * q = 0 := by rw [h₆]
                exact h₁₆₉
              exact h₁₆₈
            exact h₁₆₇
          exact h₁₆₅
        tauto
      have h₁₆₈ : (x * p : A) * q = 0 := by
        have h₁₆₉ : star (x * p) * q = 0 := by
          have h₁₇₀ : star (x * p) * q = 0 ↔ q * q = 0 := by rw [h₆]
          exact h₁₆₉
        exact h₁₆₈
      exact h₁₆₂
    tauto
  have h₁₇ : q * (x * p - p * x * p) = 0 := by
    have h₁₇₁ : q * (x * p) = 0 := h₁₅
    have h₁₇₂ : q * (p * x * p) = 0 := by
      calc
        q * (p * x * p) = (q * p) * x * p := by ring
        _ = 0 := by
          have h₁₇₃ : q * p = 0 := by
            have h₁₇₄ : q * p = 0 ↔ star (x * p) * p = 0 := by rw [h₆]
            have h₁₇₅ : star (x * p) * p = 0 := by
              have h₁₇₆ : star (x * p) * p = 0 ↔ q * p = 0 := by rw [h₆]
              exact h₁₇₆
            exact h₁₇₅
          exact h₁₇₄
        exact h₁₇₃
    calc
      q * (x * p - p * x * p) = q * (x * p) - q * (p * x * p) := by ring
      _ = 0 - 0 := by rw [h₁₇₁, h₁₇₂]
      _ = 0 := by simp
  have h₁₈ : q * (x * p - p * x * p) = x * p - p * x * p := by
    have h₁₈₁ : e * (x * p - p * x * p) = x * p - p * x * p := by
      have h₁₈₂ : e * q = q := h₁₆
      have h₁₈₃ : q * (x * p - p * x * p) = x * p - p * x * p := by
        have h₁₈₄ : e * (x * p) = x * p := h₁₄
        have h₁₈₅ : q * (x * p) = 0 := h₁₅
        have h₁₈₆ : q * (p * x * p) = 0 := by
          calc
            q * (p * x * p) = (q * p) * x * p := by ring
            _ = 0 := by
              have h₁₈₇ : q * p = 0 := by
                have h₁₈₈ : q * p = 0 ↔ star (x * p) * p = 0 := by rw [h₆]
                have h₁₈₉ : star (x * p) * p = 0 := by
                  have h₁₉₀ : star (x * p) * p = 0 ↔ q * p = 0 := by rw [h₆]
                  exact h₁₉₀
                exact h₁₈₉
              exact h₁₈₈
            exact h₁₈₇
        exact h₁₈₆
      exact h₁₈₃
    exact h₁₈₁
  have h₁₉ : x * p - p * x * p = 0 := by
    have h₁₉₁ : q * (x * p - p * x * p) = 0 := h₁₇
    have h₁₉₂ : q * (x * p - p * x * p) = x * p - p * x * p := h₁₈
    have h₁₉₃ : x * p - p * x * p = 0 := by linarith
    exact h₁₉₃
  have h₂₀ : x * p = p * x * p := by
    apply eq_of_sub_eq_zero
    linarith
  contradiction
