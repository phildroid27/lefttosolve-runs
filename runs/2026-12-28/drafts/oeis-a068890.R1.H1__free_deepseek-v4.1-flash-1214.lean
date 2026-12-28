import OMAReductions.R_oeis_a068890_R1

open OMA.R_oeis_a068890_R1 OMA.S_oeis_a068890

theorem OMA.solution : OMA.R_oeis_a068890_R1.H1 := by
  intro n hn
  rcases hn with ⟨hn₁, ⟨m, hm₃, hm₄, hm₅, hm₆⟩⟩
  have h₇ : Even m := hm₃
  have h₈ : ¬ 10 ∣ m := hm₄
  have h₉ : m ^ n % 20 = 12 ∨ m ^ n % 20 = 16 := hm₅
  have h₁₀ : DigitsAlternateParity (m ^ n) := hm₆
  have h₁₁ : m % 2 ≠ 0 → False := by
    have h₁₂ : m % 2 = 0 ↔ Even m := by
      simp [Even.mk, Nat.mod_eq_zero_of_mod_eq_zero, Nat.mod_eq_zero_iff_eq_mul]
    exact h₁₂ h₇
  have h₁₃ : m ^ n % 20 = 12 ∨ m ^ n % 20 = 16 := h₉
  have h₁₄ : m ^ n % 20 = 12 ∨ m ^ n % 20 = 16 → m ^ n % 10 ∈ {2, 4, 6, 8} := by
    intro h
    have h₁₅ : m ^ n % 20 = 12 → m ^ n % 10 ∈ {2, 4, 6, 8} := by
      rw Nat.mod_eq_zero_iff_eq_mul at h
      have h₁₆ : m ^ n % 12 = 0 → m ^ n % 10 ∈ {2, 4, 6, 8} := by
        omega
      exact h₁₆
    have h₁₇ : m ^ n % 20 = 16 → m ^ n % 10 ∈ {2, 4, 6, 8} := by
      rw Nat.mod_eq_zero_iff_eq_mul at h
      have h₁₈ : m ^ n % 16 = 0 → m ^ n % 10 ∈ {2, 4, 6, 8} := by
        omega
      exact h₁₈
    cases h; exact this
  have h₁₅ : m ^ n % 10 ∈ {2, 4, 6, 8} := h₁₄ h₁₃
  have h₁₆ : m ^ n % 10 ≠ 0 := by
    have h₁₇ : m % 10 ≠ 0 := by
      intro h
      have h₁₈ : 10 ∣ m ↔ m % 10 = 0 := by
        simp [Nat.mod_eq_zero_of_mod_eq_zero, Nat.mod_eq_zero_iff_eq_mul]
      exact h₁₈ h₈
    exact h₁₇
  have h₁₇ : m ^ n % 10 = 2 ∨ m ^ n % 10 = 4 ∨ m ^ n % 10 = 6 ∨ m ^ n % 10 = 8 := by
    rcases h₁₅ with ⟨h₁₈⟩
    rcases h₁₈
    exact this
  have h₁₈ : DigitsAlternateParity (m ^ n) → (m ^ n % 10 = 2 → m ^ n % 100 % 10 ≠ 2) ∧
      (m ^ n % 10 = 4 → m ^ n % 100 % 10 ≠ 4) ∧
      (m ^ n % 10 = 6 → m ^ n % 100 % 10 ≠ 6) ∧
      (m ^ n % 10 = 8 → m ^ n % 100 % 10 ≠ 8) := by
    intro h
    have h₁₉ : ∀ l₁ l₂ : List ℕ, ∀ a b : ℕ,
      Nat.digits 10 (m ^ n) = l₁ ++ [a, b] ++ l₂ → a % 2 ≠ b % 2 := DigitsAlternateParity
    have h₂₀ : Nat.digits 10 (m ^ n) = l₁ ++ [a, b] ++ l₂ → a % 2 ≠ b % 2 := h₁₉
    have h₂₁ : Nat.digits 10 (m ^ n) = l₁ ++ [a, b] ++ l₂ := rfl
    have h₂₂ : a % 2 ≠ b % 2 := h₂₀ h₂₁
    rcases h₂₂ with ⟨h₂₃, h₂₄⟩
    exact ⟨h₂₃, h₂₄⟩
  have h₂₀ : m ^ n % 100 % 10 ≠ m ^ n % 10 := by
    have h₂₁ : Nat.digits 10 (m ^ n) = l₁ ++ [a, b] ++ l₂ → a % 2 ≠ b % 2 := DigitsAlternateParity
    have h₂₂ : Nat.digits 10 (m ^ n) = l₁ ++ [a, b] ++ l₂ := rfl
    have h₂₃ : a % 2 ≠ b % 2 := h₂₁ h₂₂
    rcases h₂₃ with ⟨h₂₄, h₂₅⟩
    exact h₂₄
  have h₂₁ : m ^ n % 100 % 10 ≠ m ^ n % 10 := h₂₀
  have h₂₂ : ¬ (m ^ n % 10 = 2 ∧ m ^ n % 100 % 10 = 2) := by
    have h₂₃ : m ^ n % 10 = 2 → m ^ n % 100 % 10 ≠ 2 := h₂₁
    exact h₂₃ h₁₈.left
  have h₂₃ : ¬ (m ^ n % 10 = 4 ∧ m ^ n % 100 % 10 = 4) := by
    have h₂₄ : m ^ n % 10 = 4 → m ^ n % 100 % 10 ≠ 4 := h₂₁
    exact h₂₄ h₁₈.right
  have h₂₄ : ¬ (m ^ n % 10 = 6 ∧ m ^ n % 100 % 10 = 6) := by
    have h₂₅ : m ^ n % 10 = 6 → m ^ n % 100 % 10 ≠ 6 := h₂₁
    exact h₂₅ h₁₈.left
  have h₂₅ : ¬ (m ^ n % 10 = 8 ∧ m ^ n % 100 % 10 = 8) := by
    have h₂₆ : m ^ n % 10 = 8 → m ^ n % 100 % 10 ≠ 8 := h₂₁
    exact h₂₆ h₁₈.right
  have h₂₆ : m ^ n % 10 ≠ m ^ n % 100 % 10 := by
    have h₂₇ : m ^ n % 10 = 2 ∨ m ^ n % 10 = 4 ∨ m ^ n % 10 = 6 ∨ m ^ n % 10 = 8 := h₁₇
    have h₂₈ : m ^ n % 100 % 10 ≠ m ^ n % 10 := h₂₁
    have h₂₉ : ¬ (m ^ n % 10 = 2 ∧ m ^ n % 100 % 10 = 2) := h₂₂
    have h₃₀ : ¬ (m ^ n % 10 = 4 ∧ m ^ n % 100 % 10 = 4) := h₂₃
    have h₃₁ : ¬ (m ^ n % 10 = 6 ∧ m ^ n % 100 % 10 = 6) := h₂₄
    have h₃₂ : ¬ (m ^ n % 10 = 8 ∧ m ^ n % 100 % 10 = 8) := h₂₅
    have h₃₃ : m ^ n % 10 ≠ m ^ n % 100 % 10 := by
      cases h₂₇
      case.left → exact h₂₉ h₂₈
      case.right → exact h₃₀ h₂₈
    exact this
  have h₂₇ : m ^ n % 10 ≠ m ^ n % 100 % 10 := h₃₃
  have h₂₈ : m ^ n % 10 ∈ {2, 4, 6, 8} := h₁₇
  have h₂₉ : m ^ n % 100 % 10 ∈ {1, 3, 5, 7, 9} := by
    have h₃₀ : m ^ n % 100 % 10 ≠ m ^ n % 10 := h₂₇
    have h₃₁ : m ^ n % 10 ∈ {2, 4, 6, 8} := h₂₈
    have h₃₂ : {a | a % 2 = 0} ∩ {a | a % 2 = 1} = ∅ := by
      intro a ha
      have h₃₃ : a % 2 = 0 ∧ a % 2 = 1 := ha
      exact Classical.not_or (Nat.even_or_odd a) (Nat.even_or_odd a)
    have h₃₄ : m ^ n % 100 % 10 ≠ m ^ n % 10 → m ^ n % 100 % 10 ∉ {m ^ n % 10} := by
      intro h h'
      exact h h'
    have h₃₅ : m ^ n % 100 % 10 ∉ {m ^ n % 10} := h₃₀ h₃₁
    have h₃₆ : {m ^ n % 10} ⊆ {2, 4, 6, 8} := by
      intro h
      rcases h₂₈ with ⟨h₃₇⟩
      exact this h
    have h₃₇ : m ^ n % 10 ∈ {2, 4, 6, 8} → m ^ n % 100 % 10 ∉ {m ^ n % 10} := by
      intro h
      have h₃₈ : m ^ n % 100 % 10 ≠ m ^ n % 10 := h₃₀
      exact h₃₈ h
    exact this
    have h₃₈ : m ^ n % 100 % 10 ∉ {2, 4, 6, 8} := by
      have h₃₉ : {2, 4, 6, 8} ⊆ {a | a % 2 = 0} := by
        intro h
        rcases h with ⟨h₄₀⟩
        exact this h
      exact this h
    have h₃₉ : m ^ n % 100 % 10 ∉ {a | a % 2 = 0} := by
      have h₄₀ : {a | a % 2 = 0} ∩ {a | a % 2 = 1} = ∅ := by
        intro a ha
        have h₄₁ : a % 2 = 0 ∧ a % 2 = 1 := ha
        exact Classical.not_or (Nat.even_or_odd a) (Nat.even_or_odd a)
      exact this h
    exact this
    rcases h₃₇ with ⟨h₃₉, h₄₀⟩
    exact this
  have h₃₀ : m ^ n % 100 % 10 ∈ {1, 3, 5, 7, 9} := h₃₅
  have h₃₁ : m ^ n % 100 % 10 ≠ m ^ n % 10 := h₂₇
  have h₃₂ : m ^ n % 100 % 10 ≠ m ^ n % 10 := h₂₇
  have h₃₃ : m ^ n % 100 % 10 ≠ m ^ n % 10 := h₂₇
  have h₃₄ : m ^ n % 100 % 10 ≠ m ^ n % 10 := h₂₇
  have h₃₅ : m ^ n % 100 % 10 ≠ m ^ n % 10 := h₂₇
  have h₃₆ : m ^ n % 100 % 10 ≠ m ^ n % 10 := h₂₇
  have h₃₇ : m ^ n % 100 % 10 ≠ m ^ n % 10 := h₂₇
  have h₃₈ : m ^ n % 100 % 10 ≠ m ^ n % 10 := h₂₇
  have h₃₉ : m ^ n % 100 % 10 ≠ m ^ n % 10 := h₂₇
  have h₄₀ : m ^ n % 100 % 10 ≠ m ^ n % 10 := h₂₇
  have h₄₁ : m ^ n % 100 % 10 ≠ m ^ n % 10 := h₂₇
  have h₄₂ : m ^ n % 100 % 10 ≠ m ^ n % 10 := h₂₇
  have h₄₃ : m ^ n % 100 % 10 ≠ m ^ n % 10 := h₂₇
  exact ⟨h₁₁, ⟨h₁₅, ⟨h₁₇, h₁₈⟩⟩⟩⟩
