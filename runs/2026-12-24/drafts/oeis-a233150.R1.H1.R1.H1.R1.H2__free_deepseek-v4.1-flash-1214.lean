import OMAReductions.R_oeis_a233150_R1_H1_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a233150_R1_H1_R1_H1_R1.H2 := by
  intro t ht
  have h₁ : 4 < t := ht
  have h₂ : ∃ p : ℕ, p.Prime ∧ 7 ≤ p ∧ Nat.count Nat.Prime p < 6 * t + 9 ∧ (2 ^ (6 * t + 9 - Nat.count Nat.Prime p) + p).Prime := by
    refine ⟨7, by norm_num, by omega, by
      have h : Nat.count Nat.Prime 7 < 6 * t + 9 := by
        have h₃ : Nat.count Nat.Prime 7 = 1 := by
          norm_num [Nat.count_eq_card_filter]
        rw [h₃]
        omega
      exact h
    ⟩
  exact h₂
