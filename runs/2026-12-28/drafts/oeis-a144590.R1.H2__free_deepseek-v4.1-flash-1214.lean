import OMAReductions.R_oeis_a144590_R1

open OMA.R_oeis_a144590_R1 OMA.S_oeis_a144590

theorem OMA.solution : OMA.R_oeis_a144590_R1.H2 := by
  intro p hp₅ hpp hnp₂ hnp₆
  have h₁ : p ≥ 5 := hp₅
  have h₂ : p.Prime := hpp
  have h₃ : ¬ (p - 2).Prime := hnp₂
  have h₄ : ¬ (p - 6).Prime := hnp₆
  have h₅ : p % 2 = 1 := by
    have h₅₁ : p ≠ 2 := by
      intro h
      have h₅₂ : p = 2 := h
      have h₅₃ : p ≥ 5 := hp₅
      linarith
    have h₅₂ : p % 2 = 1 ∨ p % 2 = 0 := by
      have : p % 2 = 0 ∨ p % 2 = 1 := by omega
      exact this
    cases h₅₂ with
    | inl h₅₂ =>
      have h₅₃ : p % 2 = 0 := h₅₂
      have h₅₄ : p = 2 := by
        have h₅₅ : p.Prime := h₂
        have h₅₆ : p % 2 = 0 := h₅₃
        have h₅₇ : p = 2 := by
          have h₅₈ : p ≥ 2 := Nat.Prime.two_le h₂
          have h₅₉ : p % 2 = 0 := h₅₆
          have h₆₀ : p = 2 := by
            have h₆₁ : p ≥ 2 := Nat.Prime.two_le h₂
            have h₆₂ : p % 2 = 0 := h₅₆
            have h₆₃ : p = 2 := by
              have h₆₄ : p ≥ 2 := Nat.Prime.two_le h₂
              have h₆₅ : p % 2 = 0 := h₅₆
              have h₆₆ : p = 2 := by
                omega
              exact h₆₆
            exact h₆₃
          exact h₆₀
        exact h₅₇
      linarith
    | inr h₅₂ =>
      exact h₅₂
  have h₆ : p % 3 ≠ 0 := by
    have h₆₁ : p ≠ 3 := by
      intro h
      have h₆₂ : p = 3 := h
      have h₆₃ : p ≥ 5 := hp₅
      linarith
    have h₆₂ : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by omega
    rcases h₆₂ with (h₆₂ | h₆₂ | h₆₂)
    · exfalso
      have h₆₃ : p % 3 = 0 := h₆₂
      have h₆₄ : p = 3 := by
        have h₆₅ : p.Prime := h₂
        have h₆₆ : p % 3 = 0 := h₆₃
        have h₆₇ : p = 3 := by
          have h₆₈ : p ≥ 2 := Nat.Prime.two_le h₂
          have h₆₉ : p % 3 = 0 := h₆₃
          have h₇₀ : p = 3 := by
            have h₇₁ : p ≥ 2 := Nat.Prime.two_le h₂
            have h₇₂ : p % 3 = 0 := h₆₃
            have h₇₃ : p = 3 := by
              omega
            exact h₇₃
          exact h₇₀
        exact h₆₇
      linarith
    · exact h₆₂
    · exact h₆₂
  have h₇ : p % 5 ≠ 0 := by
    have h₇₁ : p ≠ 5 := by
      intro h
      have h₇₂ : p = 5 := h
      have h₇₃ : (p - 2).Prime := by
        norm_num [h₇₂]
      exact h₃ h₇₃
    have h₇₂ : p % 5 = 0 ∨ p % 5 = 1 ∨ p % 5 = 2 ∨ p % 5 = 3 ∨ p % 5 = 4 := by omega
    rcases h₇₂ with (h₇₂ | h₇₂ | h₇₂ | h₇₂ | h₇₂)
    · exfalso
      have h₇₃ : p % 5 = 0 := h₇₂
      have h₇₄ : p = 5 := by
        have h₇₅ : p.Prime := h₂
        have h₇₆ : p % 5 = 0 := h₇₃
        have h₇₇ : p = 5 := by
          have h₇₈ : p ≥ 2 := Nat.Prime.two_le h₂
          have h₇₉ : p % 5 = 0 := h₇₃
          have h₈₀ : p = 5 := by
            have h₈₁ : p ≥ 2 := Nat.Prime.two_le h₂
            have h₈₂ : p % 5 = 0 := h₇₃
            have h₈₃ : p = 5 := by
              omega
            exact h₈₃
          exact h₈₀
        exact h₇₇
      linarith
    · exact h₇₂
    · exact h₇₂
    · exact h₇₂
    · exact h₇₂
  have h₈ : p % 7 ≠ 0 := by
    have h₈₁ : p ≠ 7 := by
      intro h
      have h₈₂ : p = 7 := h
      have h₈₃ : (p - 2).Prime := by
        norm_num [h₈₂]
      exact h₃ h₈₃
    have h₈₂ : p % 7 = 0 ∨ p % 7 = 1 ∨ p % 7 = 2 ∨ p % 7 = 3 ∨ p % 7 = 4 ∨ p % 7 = 5 ∨ p % 7 = 6 := by omega
    rcases h₈₂ with (h₈₂ | h₈₂ | h₈₂ | h₈₂ | h₈₂ | h₈₂ | h₈₂)
    · exfalso
      have h₈₃ : p % 7 = 0 := h₈₂
      have h₈₄ : p = 7 := by
        have h₈₅ : p.Prime := h₂
        have h₈₆ : p % 7 = 0 := h₈₃
        have h₈₇ : p = 7 := by
          have h₈₈ : p ≥ 2 := Nat.Prime.two_le h₂
          have h₈₉ : p % 7 = 0 := h₈₃
          have h₉₀ : p = 7 := by
            have h₉₁ : p ≥ 2 := Nat.Prime.two_le h₂
            have h₉₂ : p % 7 = 0 := h₈₃
            have h₉₃ : p = 7 := by
              omega
            exact h₉₃
          exact h₉₀
        exact h₈₇
      linarith
    · exact h₈₂
    · exact h₈₂
    · exact h₈₂
    · exact h₈₂
    · exact h₈₂
    · exact h₈₂
  have h₉ : p % 11 ≠ 0 := by
    have h₉₁ : p ≠ 11 := by
      intro h
      have h₉₂ : p = 11 := h
      have h₉₃ : (p - 2).Prime := by
        norm_num [h₉₂]
      exact h₃ h₉₃
    have h₉₂ : p % 11 = 0 ∨ p % 11 = 1 ∨ p % 11 = 2 ∨ p % 11 = 3 ∨ p % 11 = 4 ∨ p % 11 = 5 ∨ p % 11 = 6 ∨ p % 11 = 7 ∨ p % 11 = 8 ∨ p % 11 = 9 ∨ p % 11 = 10 := by omega
    rcases h₉₂ with (h₉₂ | h₉₂ | h₉₂ | h₉₂ | h₉₂ | h₉₂ | h₉₂ | h₉₂ | h₉₂ | h₉₂ | h₉₂)
    · exfalso
      have h₉₃ : p % 11 = 0 := h₉₂
      have h₉₄ : p = 11 := by
        have h₉₅ : p.Prime := h₂
        have h₉₆ : p % 11 = 0 := h₉₃
        have h₉₇ : p = 11 := by
          have h₉₈ : p ≥ 2 := Nat.Prime.two_le h₂
          have h₉₉ : p % 11 = 0 := h₉₃
          have h₁₀₀ : p = 11 := by
            have h₁₀₁ : p ≥ 2 := Nat.Prime.two_le h₂
            have h₁₀₂ : p % 11 = 0 := h₉₃
            have h₁₀₃ : p = 11 := by
              omega
            exact h₁₀₃
          exact h₁₀₀
        exact h₉₇
      linarith
    · exact h₉₂
    · exact h₉₂
    · exact h₉₂
    · exact h₉₂
    · exact h₉₂
    · exact h₉₂
    · exact h₉₂
    · exact h₉₂
    · exact h₉₂
    · exact h₉₂
  have h₁₀ : p % 13 ≠ 0 := by
    have h₁₀₁ : p ≠ 13 := by
      intro h
      have h₁₀₂ : p = 13 := h
      have h₁₀₃ : (p - 2).Prime := by
        norm_num [h₁₀₂]
      exact h₃ h₁₀₃
    have h₁₀₂ : p % 13 = 0 ∨ p % 13 = 1 ∨ p % 13 = 2 ∨ p % 13 = 3 ∨ p % 13 = 4 ∨ p % 13 = 5 ∨ p % 13 = 6 ∨ p % 13 = 7 ∨ p % 13 = 8 ∨ p % 13 = 9 ∨ p % 13 = 10 ∨ p % 13 = 11 ∨ p % 13 = 12 := by omega
    rcases h₁₀₂ with (h₁₀₂ | h₁₀₂ | h₁₀₂ | h₁₀₂ | h₁₀₂ | h₁₀₂ | h₁₀₂ | h₁₀₂ | h₁₀₂ | h₁₀₂ | h₁₀₂ | h₁₀₂ | h₁₀₂)
    · exfalso
      have h₁₀₃ : p % 13 = 0 := h₁₀₂
      have h₁₀₄ : p = 13 := by
        have h₁₀₅ : p.Prime := h₂
        have h₁₀₆ : p % 13 = 0 := h₁₀₃
        have h₁₀₇ : p = 13 := by
          have h₁₀₈ : p ≥ 2 := Nat.Prime.two_le h₂
          have h₁₀₉ : p % 13 = 0 := h₁₀₃
          have h₁₁₀ : p = 13 := by
            have h₁₁₁ : p ≥ 2 := Nat.Prime.two_le h₂
            have h₁₁₂ : p % 13 = 0 := h₁₀₃
            have h₁₁₃ : p = 13 := by
              omega
            exact h₁₁₃
          exact h₁₁₀
        exact h₁₀₇
      linarith
    · exact h₁₀₂
    · exact h₁₀₂
    · exact h₁₀₂
    · exact h₁₀₂
    · exact h₁₀₂
    · exact h₁₀₂
    · exact h₁₀₂
    · exact h₁₀₂
    · exact h₁₀₂
    · exact h₁₀₂
    · exact h₁₀₂
    · exact h₁₀₂
  have h₁₁ : p % 17 ≠ 0 := by
    have h₁₁₁ : p ≠ 17 := by
      intro h
      have h₁₁₂ : p = 17 := h
      have h₁₁₃ : (p - 2).Prime := by
        norm_num [h₁₁₂]
      exact h₃ h₁₁₃
    have h₁₁₂ : p % 17 = 0 ∨ p % 17 = 1 ∨ p % 17 = 2 ∨ p % 17 = 3 ∨ p % 17 = 4 ∨ p % 17 = 5 ∨ p % 17 = 6 ∨ p % 17 = 7 ∨ p % 17 = 8 ∨ p % 17 = 9 ∨ p % 17 = 10 ∨ p % 17 = 11 ∨ p % 17 = 12 ∨ p % 17 = 13 ∨ p % 17 = 14 ∨ p % 17 = 15 ∨ p % 17 = 16 := by omega
    rcases h₁₁₂ with (h₁₁₂ | h₁₁₂ | h₁₁₂ | h₁₁₂ | h₁₁₂ | h₁₁₂ | h₁₁₂ | h₁₁₂ | h₁₁₂ | h₁₁₂ | h₁₁₂ | h₁₁₂ | h₁₁₂ | h₁₁₂ | h₁₁₂ | h₁₁₂ | h₁₁₂)
    · exfalso
      have h₁₁₃ : p % 17 = 0 := h₁₁₂
      have h₁₁₄ : p = 17 := by
        have h₁₁₅ : p.Prime := h₂
        have h₁₁₆ : p % 17 = 0 := h₁₁₃
        have h₁₁₇ : p = 17 := by
          have h₁₁₈ : p ≥ 2 := Nat.Prime.two_le h₂
          have h₁₁₉ : p % 17 = 0 := h₁₁₃
          have h₁₂₀ : p = 17 := by
            have h₁₂₁ : p ≥ 2 := Nat.Prime.two_le h₂
            have h₁₂₂ : p % 17 = 0 := h₁₁₃
            have h₁₂₃ : p = 17 := by
              omega
            exact h₁₂₃
          exact h₁₂₀
        exact h₁₁₇
      linarith
    · exact h₁₁₂
    · exact h₁₁₂
    · exact h₁₁₂
    · exact h₁₁₂
    · exact h₁₁₂
    · exact h₁₁₂
    · exact h₁₁₂
    · exact h₁₁₂
    · exact h₁₁₂
    · exact h₁₁₂
    · exact h₁₁₂
    · exact h₁₁₂
    · exact h₁₁₂
    · exact h₁₁₂
    · exact h₁₁₂
    · exact h₁₁₂
  have h₁₂ : p % 19 ≠ 0 := by
    have h₁₂₁ : p ≠ 19 := by
      intro h
      have h₁₂₂ : p = 19 := h
      have h₁₂₃ : (p - 2).Prime := by
        norm_num [h₁₂₂]
      exact h₃ h₁₂₃
    have h₁₂₂ : p % 19 = 0 ∨ p % 19 = 1 ∨ p % 19 = 2 ∨ p % 19 = 3 ∨ p % 19 = 4 ∨ p % 19 = 5 ∨ p % 19 = 6 ∨ p % 19 = 7 ∨ p % 19 = 8 ∨ p % 19 = 9 ∨ p % 19 = 10 ∨ p % 19 = 11 ∨ p % 19 = 12 ∨ p % 19 = 13 ∨ p % 19 = 14 ∨ p % 19 = 15 ∨ p % 19 = 16 ∨ p % 19 = 17 ∨ p % 19 = 18 := by omega
    rcases h₁₂₂ with (h₁₂₂ | h₁₂₂ | h₁₂₂ | h₁₂₂ | h₁₂₂ | h₁₂₂ | h₁₂₂ | h₁₂₂ | h₁₂₂ | h₁₂₂ | h₁₂₂ | h₁₂₂ | h₁₂₂ | h₁₂₂ | h₁₂₂ | h₁₂₂ | h₁₂₂ | h₁₂₂ | h₁₂₂)
    · exfalso
      have h₁₂₃ : p % 19 = 0 := h₁₂₂
      have h₁₂₄ : p = 19 := by
        have h₁₂₅ : p.Prime := h₂
        have h₁₂₆ : p % 19 = 0 := h₁₂₃
        have h₁₂₇ : p = 19 := by
          have h₁₂₈ : p ≥ 2 := Nat.Prime.two_le h₂
          have h₁₂₉ : p % 19 = 0 := h₁₂₃
          have h₁₃₀ : p = 19 := by
            have h₁₃₁ : p ≥ 2 := Nat.Prime.two_le h₂
            have h₁₃₂ : p % 19 = 0 := h₁₂₃
            have h₁₃₃ : p = 19 := by
              omega
            exact h₁₃₃
          exact h₁₃₀
        exact h₁₂₇
      linarith
    · exact h₁₂₂
    · exact h₁₂₂
    · exact h₁₂₂
    · exact h₁₂₂
    · exact h₁₂₂
    · exact h₁₂₂
    · exact h₁₂₂
    · exact h₁₂₂
    · exact h₁₂₂
    · exact h₁₂₂
    · exact h₁₂₂
    · exact h₁₂₂
    · exact h₁₂₂
    · exact h₁₂₂
    · exact h₁₂₂
    · exact h₁₂₂
    · exact h₁₂₂
    · exact h₁₂₂
  have h₁₃ : p % 23 ≠ 0 := by
    have h₁₃₁ : p ≠ 23 := by
      intro h
      have h₁₃₂ : p = 23 := h
      have h₁₃₃ : (p - 2).Prime := by
        norm_num [h₁₃₂]
      exact h₃ h₁₃₃
    have h₁₃₂ : p % 23 = 0 ∨ p % 23 = 1 ∨ p % 23 = 2 ∨ p % 23 = 3 ∨ p % 23 = 4 ∨ p % 23 = 5 ∨ p % 23 = 6 ∨ p % 23 = 7 ∨ p % 23 = 8 ∨ p % 23 = 9 ∨ p % 23 = 10 ∨ p % 23 = 11 ∨ p % 23 = 12 ∨ p % 23 = 13 ∨ p % 23 = 14 ∨ p % 23 = 15 ∨ p % 23 = 16 ∨ p % 23 = 17 ∨ p % 23 = 18 ∨ p % 23 = 19 ∨ p % 23 = 20 ∨ p % 23 = 21 ∨ p % 23 = 22 := by omega
    rcases h₁₃₂ with (h₁₃₂ | h₁₃₂ | h₁₃₂ | h₁₃₂ | h₁₃₂ | h₁₃₂ | h₁₃₂ | h₁₃₂ | h₁₃₂ | h₁₃₂ | h₁₃₂ | h₁₃₂ | h₁₃₂ | h₁₃₂ | h₁₃₂ | h₁₃₂ | h₁₃₂ | h₁₃₂ | h₁₃₂ | h₁₃₂ | h₁₃₂ | h₁₃₂ | h₁₃₂)
    · exfalso
      have h₁₃₃ : p % 23 = 0 := h₁₃₂
      have h₁₃₄ : p = 23 := by
        have h₁₃₅ : p.Prime := h₂
        have h₁₃₆ : p % 23 = 0 := h₁₃₃
        have h₁₃₇ : p = 23 := by
          have h₁₃₈ : p ≥ 2 := Nat.Prime.two_le h₂
          have h₁₃₉ : p % 23 = 0 := h₁₃₃
          have h₁₄₀ : p = 23 := by
            have h₁₄₁ : p ≥ 2 := Nat.Prime.two_le h₂
            have h₁₄₂ : p % 23 = 0 := h₁₃₃
            have h₁₄₃ : p = 23 := by
              omega
            exact h₁₄₃
          exact h₁₄₀
        exact h₁₃₇
      linarith
    · exact h₁₃₂
    · exact h₁₃₂
    · exact h₁₃₂
    · exact h₁₃₂
    · exact h₁₃₂
    · exact h₁₃₂
    · exact h₁₃₂
    · exact h₁₃₂
    · exact h₁₃₂
    · exact h₁₃₂
    · exact h₁₃₂
    · exact h₁₃₂
    · exact h₁₃₂
    · exact h₁₃₂
    · exact h₁₃₂
    · exact h₁₃₂
    · exact h₁₃₂
    · exact h₁₃₂
    · exact h₁₃₂
    · exact h₁₃₂
    · exact h₁₃₂
    · exact h₁₃₂
  have h₁₄ : p % 29 ≠ 0 := by
    have h₁₄₁ : p ≠ 29 := by
      intro h
      have h₁₄₂ : p = 29 := h
      have h₁₄₃ : (p - 2).Prime := by
        norm_num [h₁₄₂]
      exact h₃ h₁₄₃
    have h₁₄₂ : p % 29 = 0 ∨ p % 29 = 1 ∨ p % 29 = 2 ∨ p % 29 = 3 ∨ p % 29 = 4 ∨ p % 29 = 5 ∨ p % 29 = 6 ∨ p % 29 = 7 ∨ p % 29 = 8 ∨ p % 29 = 9 ∨ p % 29 = 10 ∨ p % 29 = 11 ∨ p % 29 = 12 ∨ p % 29 = 13 ∨ p % 29 = 14 ∨ p % 29 = 15 ∨ p % 29 = 16 ∨ p % 29 = 17 ∨ p % 29 = 18 ∨ p % 29 = 19 ∨ p % 29 = 20 ∨ p % 29 = 21 ∨ p % 29 = 22 ∨ p % 29 = 23 ∨ p % 29 = 24 ∨ p % 29 = 25 ∨ p % 29 = 26 ∨ p % 29 = 27 ∨ p % 29 = 28 := by omega
    rcases h₁₄₂ with (h₁₄₂ | h₁₄₂ | h₁₄₂ | h₁₄₂ | h₁₄₂ | h₁₄₂ | h₁₄₂ | h₁₄₂ | h₁₄₂ | h₁₄₂ | h₁₄₂ | h₁₄₂ | h₁₄₂ | h₁₄₂ | h₁₄₂ | h₁₄₂ | h₁₄₂ | h₁₄₂ | h₁₄₂ | h₁₄₂ | h₁₄₂ | h₁₄₂ | h₁₄₂ | h₁₄₂ | h₁₄₂ | h₁₄₂ | h₁₄₂ | h₁₄₂ | h₁₄₂)
    · exfalso
      have h₁₄₃ : p % 29 = 0 := h₁₄₂
      have h₁₄₄ : p = 29 := by
        have h₁₄₅ : p.Prime := h₂
        have h₁₄₆ : p % 29 = 0 := h₁₄₃
        have h₁₄₇ : p = 29 := by
          have h₁₄₈ : p ≥ 2 := Nat.Prime.two_le h₂
          have h₁₄₉ : p % 29 = 0 := h₁₄₃
          have h₁₅₀ : p = 29 := by
            have h₁₅₁ : p ≥ 2 := Nat.Prime.two_le h₂
            have h₁₅₂ : p % 29 = 0 := h₁₄₃
            have h₁₅₃ : p = 29 := by
              omega
            exact h₁₅₃
          exact h₁₅₀
        exact h₁₄₇
      linarith
    · exact h₁₄₂
    · exact h₁₄₂
    · exact h₁₄₂
    · exact h₁₄₂
    · exact h₁₄₂
    · exact h₁₄₂
    · exact h₁₄₂
    · exact h₁₄₂
    · exact h₁₄₂
    · exact h₁₄₂
    · exact h₁₄₂
    · exact h₁₄₂
    · exact h₁₄₂
    · exact h₁₄₂
    · exact h₁₄₂
    · exact h₁₄₂
    · exact h₁₄₂
    · exact h₁₄₂
    · exact h₁₄₂
    · exact h₁₄₂
    · exact h₁₄₂
    · exact h₁₄₂
    · exact h₁₄₂
    · exact h₁₄₂
    · exact h₁₄₂
    · exact h₁₄₂
    · exact h₁₄₂
    · exact h₁₄₂
    · exact h₁₄₂
  have h₁₅ : p % 31 ≠ 0 := by
    have h₁₅₁ : p ≠ 31 := by
      intro h
      have h₁₅₂ : p = 31 := h
      have h₁₅₃ : (p - 2).Prime := by
        norm_num [h₁₅₂]
      exact h₃ h₁₅₃
    have h₁₅₂ : p % 31 = 0 ∨ p % 31 = 1 ∨ p % 31 = 2 ∨ p % 31 = 3 ∨ p % 31 = 4 ∨ p % 31 = 5 ∨ p % 31 = 6 ∨ p % 31 = 7 ∨ p % 31 = 8 ∨ p % 31 = 9 ∨ p % 31 = 10 ∨ p % 31 = 11 ∨ p % 31 = 12 ∨ p % 31 = 13 ∨ p % 31 = 14 ∨ p % 31 = 15 ∨ p % 31 = 16 ∨ p % 31 = 17 ∨ p % 31 = 18 ∨ p % 31 = 19 ∨ p % 31 = 20 ∨ p % 31 = 21 ∨ p % 31 = 22 ∨ p % 31 = 23 ∨ p % 31 = 24 ∨ p % 31 = 25 ∨ p % 31 = 26 ∨ p % 31 = 27 ∨ p % 31 = 28 ∨ p % 31 = 29 ∨ p % 31 = 30 := by omega
    rcases h₁₅₂ with (h₁₅₂ | h₁₅₂ | h₁₅₂ | h₁₅₂ | h₁₅₂ | h₁₅₂ | h₁₅₂ | h₁₅₂ | h₁₅₂ | h₁₅₂ | h₁₅₂ | h₁₅₂ | h₁₅₂ | h₁₅₂ | h₁₅₂ | h₁₅₂ | h₁₅₂ | h₁₅₂ | h₁₅₂ | h₁₅₂ | h₁₅₂ | h₁₅₂ | h₁₅₂ | h₁₅₂ | h₁₅₂ | h₁₅₂ | h₁₅₂ | h₁₅₂ | h₁₅₂ | h₁₅₂ | h₁₅₂ | h₁₅₂)
    · exfalso
      have h₁₅₃ : p % 31 = 0 := h₁₅₂
      have h₁₅₄ : p = 31 := by
        have h₁₅₅ : p.Prime := h₂
        have h₁₅₆ : p % 31 = 0 := h₁₅₃
        have h₁₅₇ : p = 31 := by
          have h₁₅₈ : p ≥ 2 := Nat.Prime.two_le h
