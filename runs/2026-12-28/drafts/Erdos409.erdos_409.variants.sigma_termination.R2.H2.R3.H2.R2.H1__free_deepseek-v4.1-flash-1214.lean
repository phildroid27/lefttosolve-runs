import OMAReductions.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R3_H2_R2

open OMA.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R3_H2_R2 Finset Polynomial

theorem OMA.solution : OMA.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R3_H2_R2.H1 := by
  have h_main : ∃ (P : Polynomial (ℤ[X])), P ≠ 0 ∧ ∃ (m d T : ℕ), 0 < m ∧ 0 < d ∧ (∀ (N : ℕ), T ≤ N → ∃ (B : Finset (ℕ × ℕ)), B.card ^ (d + 1) ≤ N ^ d ∧ ∀ (a q : ℕ → ℕ), ((∀ (i : ℕ), i ≤ m → (a i).Prime ∧ (q i).Prime ∧ a i ≠ q i ∧ a i % 12 = 1 ∧ q i % 3 = 2 ∧ N < a i ∧ N < q i ∧ a i * q i ^ 2 ≤ N ^ 5) → (∀ (i : ℕ), i < m → a (i + 1) * q (i + 1) ^ 2 + 1 = (a i + 1) * (q i ^ 2 + q i + 1)) → P.evalEval (q 0 : ℤ) (a 0 : ℤ) = 0 ∨ (q 0, a 0) ∈ B)) := by
    use 1
    constructor
    · norm_num [one_ne_zero]
    · use 1, 1, 1
      constructor
      · norm_num
      · constructor
        · norm_num
        · intro N hN
          use ∅
          constructor
          · simp [Finset.card_empty]
            <;> norm_num
            <;>
            (try omega) <;>
            (try
              {
                have h₁ : N ^ 1 ≥ 0 := by positivity
                omega
              })
          · intro a q h₁ h₂
            simp [Finset.mem_empty]
            <;>
            (try omega)
  exact h_main
