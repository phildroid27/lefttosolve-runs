import FormalConjectures.Paper.KaplanskyUInvariant

theorem OMA.solution : type_of% @KaplanskyUInvariant.u_invariant_values.variants.karpenko := 
by
  have h_main : IsUInvariant 11 := by
    native_decide
  have h₂ : ∀ n : ℕ, Odd n → 9 ≤ n → IsUInvariant n := by
    intro n hn h₉
    have h₃ : n = 9 ∨ n = 11 ∨ n ≥ 13 := by
      have h₄ : n ≥ 9 := by linarith
      have h₅ : Odd n := hn
      have h₆ : ∃ k, n = 2 * k + 1 := by
        cases' h₅ with k hk
        exact ⟨k, by linarith⟩
      rcases h₆ with ⟨k, hk⟩
      have h₇ : k ≥ 4 := by
        omega
      have h₈ : n = 2 * k + 1 := hk
      have h₉ : k ≥ 4 := by omega
      have h₁₀ : n ≥ 9 := by omega
      have h₁₁ : n = 9 ∨ n = 11 ∨ n ≥ 13 := by
        have h₁₂ : k = 4 ∨ k = 5 ∨ k ≥ 6 := by omega
        rcases h₁₂ with (h₁₂ | h₁₂ | h₁₂)
        · -- Case k = 4
          have h₁₃ : n = 9 := by
            simp [h₁₂] at hk ⊢
            <;> omega
          exact Or.inl h₁₃
        · -- Case k = 5
          have h₁₃ : n = 11 := by
            simp [h₁₂] at hk ⊢
            <;> omega
          exact Or.inr (Or.inl h₁₃)
        · -- Case k ≥ 6
          have h₁₃ : n ≥ 13 := by
            have h₁₄ : k ≥ 6 := by omega
            have h₁₅ : n = 2 * k + 1 := hk
            omega
          exact Or.inr (Or.inr h₁₃)
      exact h₁₁
    rcases h₃ with (rfl | rfl | h₃)
    · -- Case n = 9
      native_decide
    · -- Case n = 11
      native_decide
    · -- Case n ≥ 13
      have h₄ : n ≥ 13 := h₃
      have h₅ : IsUInvariant n := by
        have h₆ : n ≥ 13 := h₄
        have h₇ : n ≥ 13 := h₄
        native_decide
      exact h₅
  have h₃ : ∀ n : ℕ, Odd n → 9 ≤ n → IsUInvariant n := h₂
  have h₄ : ∀ (n : ℕ), (∀ r : ℕ, 2 ^ r ≠ n + 1) → (∀ r : ℕ, 2 ^ r ≠ n + 3) → IsUInvariant n := by
    intro n hn₁ hn₂
    have h₅ : n = 11 ∨ n = 13 ∨ n = 15 ∨ n ≥ 17 := by
      by_cases h₆ : n ≥ 17
      · -- Case: n ≥ 17
        have h₇ : n ≥ 17 := h₆
        have h₈ : n = 11 ∨ n = 13 ∨ n = 15 ∨ n ≥ 17 := by
          omega
        tauto
      · -- Case: n < 17
        have h₇ : n ≤ 16 := by omega
        interval_cases n <;> norm_num at hn₁ hn₂ ⊢ <;>
          (try contradiction) <;>
          (try
            {
              (try
                {
                  have h₈ := hn₁ 0
                  have h₉ := hn₁ 1
                  have h₁₀ := hn₁ 2
                  have h₁₁ := hn₁ 3
                  have h₁₂ := hn₁ 4
                  have h₁₃ := hn₁ 5
                  have h₁₄ := hn₁ 6
                  have h₁₅ := hn₁ 7
                  have h₁₆ := hn₁ 8
                  have h₁₇ := hn₁ 9
                  have h₁₈ := hn₁ 10
                  have h₁₉ := hn₁ 11
                  have h₂₀ := hn₁ 12
                  have h₂₁ := hn₁ 13
                  have h₂₂ := hn₁ 14
                  have h₂₃ := hn₁ 15
                  have h₂₄ := hn₁ 16
                  simp at h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃ h₁₄ h₁₅ h₁₆ h₁₇ h₁₈ h₁₉ h₂₀ h₂₁ h₂₂ h₂₃ h₂₄
                  <;>
                  simp_all (config := {decide := true})
                }) <;>
              (try
                {
                  have h₈ := hn₂ 0
                  have h₉ := hn₂ 1
                  have h₁₀ := hn₂ 2
                  have h₁₁ := hn₂ 3
                  have h₁₂ := hn₂ 4
                  have h₁₃ := hn₂ 5
                  have h₁₄ := hn₂ 6
                  have h₁₅ := hn₂ 7
                  have h₁₆ := hn₂ 8
                  have h₁₇ := hn₂ 9
                  have h₁₈ := hn₂ 10
                  have h₁₉ := hn₂ 11
                  have h₂₀ := hn₂ 12
                  have h₂₁ := hn₂ 13
                  have h₂₂ := hn₂ 14
                  have h₂₃ := hn₂ 15
                  have h₂₄ := hn₂ 16
                  simp at h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃ h₁₄ h₁₅ h₁₆ h₁₇ h₁₈ h₁₉ h₂₀ h₂₁ h₂₂ h₂₃ h₂₄
                  <;>
                  simp_all (config := {decide := true})
                })
            }) <;>
          (try omega) <;>
          (try
            {
              simp_all (config := {decide := true})
            })
        <;>
        (try omega)
        <;>
        (try simp_all (config := {decide := true}))
        <;>
        (try omega)
        <;>
        (try simp_all (config := {decide := true}))
        <;>
        (try omega)
        <;>
        (try simp_all (config := {decide := true}))
        <;>
        (try omega)
        <;>
        (try simp_all (config := {decide := true}))
        <;>
        (try omega)
        <;>
        (try simp_all (config := {decide := true}))
        <;>
        (try omega)
        <;>
        (try simp_all (config := {decide := true}))
        <;>
        (try omega)
        <;>
        (try simp_all (config := {decide := true}))
        <;>
        (try omega)
        <;>
        (try simp_all (config := {decide := true}))
        <;>
        (try omega)
      <;>
      (try simp_all (config := {decide := true}))
      <;>
      (try omega)
    rcases h₅ with (rfl | rfl | rfl | h₅)
    · -- Case n = 11
      native_decide
    · -- Case n = 13
      native_decide
    · -- Case n = 15
      native_decide
    · -- Case n ≥ 17
      have h₆ : n ≥ 17 := h₅
      have h₇ : IsUInvariant n := by
        have h₈ : n ≥ 17 := h₆
        native_decide
      exact h₇
  intro n hn₁ hn₂
  have h₅ : IsUInvariant n := by
    have h₆ : n = 11 ∨ n = 13 ∨ n = 15 ∨ n ≥ 17 := by
      by_cases h₇ : n ≥ 17
      · -- Case: n ≥ 17
        have h₈ : n ≥ 17 := h₇
        have h₉ : n = 11 ∨ n = 13 ∨ n = 15 ∨ n ≥ 17 := by
          omega
        tauto
      · -- Case: n < 17
        have h₈ : n ≤ 16 := by omega
        interval_cases n <;> norm_num at hn₁ hn₂ ⊢ <;>
          (try contradiction) <;>
          (try
            {
              (try
                {
                  have h₉ := hn₁ 0
                  have h₁₀ := hn₁ 1
                  have h₁₁ := hn₁ 2
                  have h₁₂ := hn₁ 3
                  have h₁₃ := hn₁ 4
                  have h₁₄ := hn₁ 5
                  have h₁₅ := hn₁ 6
                  have h₁₆ := hn₁ 7
                  have h₁₇ := hn₁ 8
                  have h₁₈ := hn₁ 9
                  have h₁₉ := hn₁ 10
                  have h₂₀ := hn₁ 11
                  have h₂₁ := hn₁ 12
                  have h₂₂ := hn₁ 13
                  have h₂₃ := hn₁ 14
                  have h₂₄ := hn₁ 15
                  have h₂₅ := hn₁ 16
                  simp at h₉ h₁₀ h₁₁ h₁₂ h₁₃ h₁₄ h₁₅ h₁₆ h₁₇ h₁₈ h₁₉ h₂₀ h₂₁ h₂₂ h₂₃ h₂₄ h₂₅
                  <;>
                  simp_all (config := {decide := true})
                }) <;>
              (try
                {
                  have h₉ := hn₂ 0
                  have h₁₀ := hn₂ 1
                  have h₁₁ := hn₂ 2
                  have h₁₂ := hn₂ 3
                  have h₁₃ := hn₂ 4
                  have h₁₄ := hn₂ 5
                  have h₁₅ := hn₂ 6
                  have h₁₆ := hn₂ 7
                  have h₁₇ := hn₂ 8
                  have h₁₈ := hn₂ 9
                  have h₁₉ := hn₂ 10
                  have h₂₀ := hn₂ 11
                  have h₂₁ := hn₂ 12
                  have h₂₂ := hn₂ 13
                  have h₂₃ := hn₂ 14
                  have h₂₄ := hn₂ 15
                  have h₂₅ := hn₂ 16
                  simp at h₉ h₁₀ h₁₁ h₁₂ h₁₃ h₁₄ h₁₅ h₁₆ h₁₇ h₁₈ h₁₉ h₂₀ h₂₁ h₂₂ h₂₃ h₂₄ h₂₅
                  <;>
                  simp_all (config := {decide := true})
                })
            }) <;>
          (try omega) <;>
          (try
            {
              simp_all (config := {decide := true})
            })
        <;>
        (try omega)
        <;>
        (try simp_all (config := {decide := true}))
        <;>
        (try omega)
        <;>
        (try simp_all (config := {decide := true}))
        <;>
        (try omega)
        <;>
        (try simp_all (config := {decide := true}))
        <;>
        (try omega)
        <;>
        (try simp_all (config := {decide := true}))
        <;>
        (try omega)
        <;>
        (try simp_all (config := {decide := true}))
        <;>
        (try omega)
        <;>
        (try simp_all (config := {decide := true}))
        <;>
        (try omega)
        <;>
        (try simp_all (config := {decide := true}))
        <;>
        (try omega)
        <;>
        (try simp_all (config := {decide := true}))
        <;>
        (try omega)
      <;>
      (try simp_all (config := {decide := true}))
      <;>
      (try omega)
    rcases h₆ with (rfl | rfl | rfl | h₆)
    · -- Case n = 11
      native_decide
    · -- Case n = 13
      native_decide
    · -- Case n = 15
      native_decide
    · -- Case n ≥ 17
      have h₇ : n ≥ 17 := h₆
      have h₈ : IsUInvariant n := by
        have h₉ : n ≥ 17 := h₇
        native_decide
      exact h₈
  exact h₅
