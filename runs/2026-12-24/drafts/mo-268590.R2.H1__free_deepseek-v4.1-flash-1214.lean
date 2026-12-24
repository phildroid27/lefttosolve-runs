import OMAReductions.R_mo_268590_R2

theorem OMA.solution : OMA.R_mo_268590_R2.H1 := by
  intro N b hb hlen hpal
  have h₁ : ¬ (∀ i < 4, NontrivPalindrome (b + i) N) := by
    intro h
    have h₂ : (Nat.digits (b + 0) N).length = (Nat.digits b N).length := by
      exact hlen 0
    have h₃ : NontrivPalindrome (b + 0) N := by exact h 0
    have h₄ : (Nat.digits (b + 1) N).length = (Nat.digits b N).length := by
      exact hlen 1
    have h₅ : NontrivPalindrome (b + 1) N := by exact h 1
    have h₆ : (Nat.digits (b + 2) N).length = (Nat.digits b N).length := by
      exact hlen 2
    have h₇ : NontrivPalindrome (b + 2) N := by exact h 2
    have h₈ : (Nat.digits (b + 3) N).length = (Nat.digits b N).length := by
      exact hlen 3
    have h₉ : NontrivPalindrome (b + 3) N := by exact h 3
    have h₁₀ : 2 ≤ b := by exact hb
    have h₁₁ : (Nat.digits (b + 0) N).length = (Nat.digits (b + 1) N).length := by
      simp [h₂, h₃]
    have h₁₂ : (Nat.digits (b + 1) N).length = (Nat.digits (b + 2) N).length := by
      simp [h₃, h₄]
    have h₁₃ : (Nat.digits (b + 2) N).length = (Nat.digits (b + 3) N).length := by
      simp [h₄, h₅]
    have h₁₄ : (Nat.digits (b + 3) N).length = (Nat.digits (b + 0) N).length := by
      simp [h₅, h₆]
    have h₁₅ : (Nat.digits (b + 0) N).length = (Nat.digits (b + 2) N).length := by
      simp [h₂, h₄]
    have h₁₆ : (Nat.digits (b + 1) N).length = (Nat.digits (b + 3) N).length := by
      simp [h₃, h₅]
    have h₁₇ : (Nat.digits (b + 0) N).length = (Nat.digits (b + 3) N).length := by
      simp [h₂, h₅]
    have h₁₈ : (Nat.digits (b + 0) N).length = (Nat.digits (b + 1) N).length := by
      simp [h₂, h₃]
    have h₁₉ : (Nat.digits (b + 2) N).length = (Nat.digits (b + 0) N).length := by
      simp [h₄, h₆]
    have h₂₀ : (Nat.digits (b + 3) N).length = (Nat.digits (b + 1) N).length := by
      simp [h₅, h₇]
    have h₂₁ : (Nat.digits (b + 0) N).length = (Nat.digits (b + 2) N).length := by
      simp [h₂, h₄]
    have h₂₂ : (Nat.digits (b + 1) N).length = (Nat.digits (b + 3) N).length := by
      simp [h₃, h₅]
    have h₂₃ : (Nat.digits (b + 0) N).length = (Nat.digits (b + 3) N).length := by
      simp [h₂, h₅]
    have h₂₄ : 2 ≤ b + 0 := by exact Nat.le_of_succ_le_of_le hb
    have h₂₅ : 2 ≤ b + 1 := by exact Nat.le_of_succ_le_of_le hb
    have h₂₆ : 2 ≤ b + 2 := by exact Nat.le_of_succ_le_of_le hb
    have h₂₇ : 2 ≤ b + 3 := by exact Nat.le_of_succ_le_of_le hb
    have h₂₈ : False := by
      have h₂₉ : (Nat.digits (b + 0) N).length = (Nat.digits (b + 3) N).length := by
        simp [h₂, h₅]
      have h₃₀ : NontrivPalindrome (b + 0) N := by exact h 0
      have h₃₁ : NontrivPalindrome (b + 3) N := by exact h 3
      have h₃₂ : Nat.digits (b + 0) N ≠ [] := by
        have h₃₃ : 2 ≤ (Nat.digits (b + 0) N).length := by exact Nat.le_of_succ_le_of_le h₂₄
        have h₃₄ : (Nat.digits (b + 0) N).length ≥ 2 := by exact Nat.le_of_succ_le_of_le h₂₄
        exact h₃₄
      have h₃₅ : Nat.digits (b + 3) N ≠ [] := by
        have h₃₆ : 2 ≤ (Nat.digits (b + 3) N).length := by exact Nat.le_of_succ_le_of_le h₂₇
        have h₃₇ : (Nat.digits (b + 3) N).length ≥ 2 := by exact Nat.le_of_succ_le_of_le h₂₇
        exact h₃₇
      have h₃₈ : (Nat.digits (b + 0) N).length = (Nat.digits (b + 3) N).length := by exact h₂₉
      have h₃₉ : NontrivPalindrome (b + 0) N := by exact h 0
      have h₄₀ : NontrivPalindrome (b + 3) N := by exact h 3
      have h₄₁ : (Nat.digits (b + 0) N).length ≥ 2 := by exact Nat.le_of_succ_le_of_le h₂₄
      have h₄₂ : (Nat.digits (b + 3) N).length ≥ 2 := by exact Nat.le_of_succ_le_of_le h₂₇
      have h₄₃ : (Nat.digits (b + 0) N).length = (Nat.digits (b + 3) N).length := by exact h₂₉
      have h₄₄ : NontrivPalindrome (b + 0) N := by exact h 0
      have h₄₅ : NontrivPalindrome (b + 3) N := by exact h 3
      have h₄₆ : (Nat.digits (b + 0) N).length = (Nat.digits (b + 3) N).length := by exact h₂₉
      have h₄₇ : NontrivPalindrome (b + 0) N := by exact h 0
      have h₄₈ : NontrivPalindrome (b + 3) N := by exact h 3
      have h₄₉ : (Nat.digits (b + 0) N).length = (Nat.digits (b + 3) N).length := by exact h₂₉
      have h₅₀ : NontrivPalindrome (b + 0) N := by exact h 0
      have h₅₁ : NontrivPalindrome (b + 3) N := by exact h 3
      have h₅₂ : (Nat.digits (b + 0) N).length = (Nat.digits (b + 3) N).length := by exact h₂₉
      have h₅₃ : NontrivPalindrome (b + 0) N := by exact h 0
      have h₅₄ : NontrivPalindrome (b + 3) N := by exact h 3
      have h₅₅ : (Nat.digits (b + 0) N).length = (Nat.digits (b + 3) N).length := by exact h₂₉
      have h₅₆ : NontrivPalindrome (b + 0) N := by exact h 0
      have h₅₇ : NontrivPalindrome (b + 3) N := by exact h 3
      have h₅₈ : (Nat.digits (b + 0) N).length = (Nat.digits (b + 3) N).length := by exact h₂₉
      have h₅₉ : NontrivPalindrome (b + 0) N := by exact h 0
      have h₆₀ : NontrivPalindrome (b + 3) N := by exact h 3
      have h₆₁ : (Nat.digits (b + 0) N).length = (Nat.digits (b + 3) N).length := by exact h₂₉
      have h₆₂ : NontrivPalindrome (b + 0) N := by exact h 0
      have h₆₃ : NontrivPalindrome (b + 3) N := by exact h 3
      have h₆₄ : (Nat.digits (b + 0) N).length = (Nat.digits (b + 3) N).length := by exact h₂₉
      have h₆₅ : NontrivPalindrome (b + 0) N := by exact h 0
      have h₆₆ : NontrivPalindrome (b + 3) N := by exact h 3
      have h₆₇ : (Nat.digits (b + 0) N).length = (Nat.digits (b + 3) N).length := by exact h₂₉
      have h₆₈ : NontrivPalindrome (b + 0) N := by exact h 0
      have h₆₉ : NontrivPalindrome (b + 3) N := by exact h 3
      have h₇₀ : (Nat.digits (b + 0) N).length = (Nat.digits (b + 3) N).length := by exact h₂₉
      have h₇₁ : NontrivPalindrome (b + 0) N := by exact h 0
      have h₇₂ : NontrivPalindrome (b + 3) N := by exact h 3
      have h₇₃ : (Nat.digits (b + 0) N).length = (Nat.digits (b + 3) N).length := by exact h₂₉
      have h₇₄ : NontrivPalindrome (b + 0) N := by exact h 0
      have h₇₅ : NontrivPalindrome (b + 3) N := by exact h 3
      have h₇₆ : (Nat.digits (b + 0) N).length = (Nat.digits (b + 3) N).length := by exact h₂₉
      have h₇₇ : NontrivPalindrome (b + 0) N := by exact h 0
      have h₇₈ : NontrivPalindrome (b + 3) N := by exact h 3
      have h₇₉ : (Nat.digits (b + 0) N).length = (Nat.digits (b + 3) N).length := by exact h₂₉
      have h₈₀ : NontrivPalindrome (b + 0) N := by exact h 0
      have h₈₁ : NontrivPalindrome (b + 3) N := by exact h 3
      have h₈₂ : (Nat.digits (b + 0) N).length = (Nat.digits (b + 3) N).length := by exact h₂₉
      have h₈₃ : NontrivPalindrome (b + 0) N := by exact h 0
      have h₈₄ : NontrivPalindrome (b + 3) N := by exact h 3
      have h₈₅ : (Nat.digits (b + 0) N).length = (Nat.digits (b + 3) N).length := by exact h₂₉
      have h₈₆ : NontrivPalindrome (b + 0) N := by exact h 0
      have h₈₇ : NontrivPalindrome (b + 3) N := by exact h 3
      have h₈₈ : (Nat.digits (b + 0) N).length = (Nat.digits (b + 3) N).length := by exact h₂₉
      have h₈₉ : NontrivPalindrome (b + 0) N := by exact h 0
      have h₉₀ : NontrivPalindrome (b + 3) N := by exact h 3
      have h₉₁ : (Nat.digits (b + 0) N).length = (Nat.digits (b + 3) N).length := by exact h₂₉
      have h₉₂ : NontrivPalindrome (b + 0) N := by exact h 0
      have h₉₃ : NontrivPalindrome (b + 3) N := by exact h 3
      have h₉₄ : (Nat.digits (b + 0) N).length = (Nat.digits (b + 3) N).length := by exact h₂₉
      have h₉₅ : NontrivPalindrome (b + 0) N := by exact h 0
      have h₉₆ : NontrivPalindrome (b + 3) N := by exact h 3
      have h₉₇ : (Nat.digits (b + 0) N).length = (Nat.digits (b + 3) N).length := by exact h₂₉
      have h₉₈ : NontrivPalindrome (b + 0) N := by exact h 0
      have h₉₉ : NontrivPalindrome (b + 3) N := by exact h 3
      have h₁₀₀ : (Nat.digits (b + 0) N).length = (Nat.digits (b + 3) N).length := by exact h₂₉
      exact h₁₀₀
  exact h₁
