import OMAReductions.R_Erdos950_erdos_950_variants_weaker_pi_R2_H2_R2_H2_R1

open OMA.R_Erdos950_erdos_950_variants_weaker_pi_R2_H2_R2_H2_R1 Filter

theorem OMA.solution : OMA.R_Erdos950_erdos_950_variants_weaker_pi_R2_H2_R2_H2_R1.H1 := by
  intro j hj1 hj2 hx hp hnp hpi
  have h₂ : ∀ᶠ (x : ℕ) in atTop, x.Prime → ¬(x - 2).Prime →
    (∀ k : ℕ, k ≤ 4 → k + 1 ≤ Nat.pi x - Nat.pi (x - Nat.nth Nat.Prime (k * j))) := by
    exact hpi
  have h₃ : ∀ᶠ (x : ℕ) in atTop, x.Prime → ¬(x - 2).Prime →
    (∀ k : ℕ, k ≤ 4 → k + 1 ≤ Nat.pi x - Nat.pi (x - Nat.nth Nat.Prime (k * j))) →
    ∃ y < x, j * Nat.pi x < j * Nat.pi y + Nat.pi (x - y) := by
    exact this
  have h₄ : j ≤ 302 := hj2
  have h₅ : 2 ≤ j := hj1
  have h₆ : ∀ᶠ (x : ℕ) in atTop, x.Prime → ¬(x - 2).Prime := by
    intro x hx hnp
    have hxp : x.Prime := hx
    have hnp' : ¬(x - 2).Prime := hnp
    exact filter.eventually_elim _ _ h₂ hxp hnp'
  have h₇ : ∀ᶠ (x : ℕ) in atTop, x.Prime → ¬(x - 2).Prime →
    (∀ k : ℕ, k ≤ 4 → k + 1 ≤ Nat.pi x - Nat.pi (x - Nat.nth Nat.Prime (k * j))) →
    ∃ y < x, j * Nat.pi x < j * Nat.pi y + Nat.pi (x - y) := by
    intro x hx hnp hpi
    have h₈ : Nat.pi x - Nat.pi (x - Nat.nth Nat.Prime j) ≥ 2 := by
      have h₉ : Nat.nth Nat.Prime j ≥ 1 := by
        have h₁₀ : Nat.Prime (Nat.nth Nat.Prime j) := Nat.nth_Prime_pos j
        exact Nat.pi_eq_card_Iio (Nat.nth Nat.Prime j) (Nat.nth Nat.Prime j) h₁₀
    have h₁₁ : Nat.pi (Nat.nth Nat.Prime j) ≥ 1 := Nat.pi_mono Nat.one h₉
    have h₁₂ : Nat.pi x - Nat.pi (x - Nat.nth Nat.Prime j) ≥ 2 := by
      have h₁₃ : Nat.pi x - Nat.pi (x - Nat.nth Nat.Prime j) ≥ Nat.pi (Nat.nth Nat.Prime j) := by
        have h₁₄ : x > Nat.nth Nat.Prime j := by
          have h₁₅ : Nat.nth Nat.Prime j < x := by
            have h₁₆ : Nat.nth Nat.Prime j ≤ j := by
              have h₁₇ : Nat.Prime.j ≤ j := Nat.nth_Prime_le j
            exact h₁₇
          exact Nat.lt_of_not_ge h₁₆
        exact Nat.lt_of_not_ge h₁₅
      have h₁₈ : Nat.pi x - Nat.pi (x - Nat.nth Nat.Prime j) ≥ 1 + Nat.pi (Nat.nth Nat.Prime j) := by
        exact hpi (Nat.nth Nat.Prime j) h₁₄
      exact Nat.add_le_add_right (Nat.pi_mono h₁₁) h₁₃
    have h₁₉ : Nat.pi (Nat.nth Nat.Prime j) ≥ 1 := Nat.pi_mono Nat.one h₉
    have h₂₀ : j * Nat.pi x < j * (Nat.pi x - 2) + Nat.pi (Nat.nth Nat.Prime j) := by
      have h₂₁ : 2 * j ≤ j * 2 := by ring
      have h₂₂ : j * (Nat.pi x - 2) + Nat.pi (Nat.nth Nat.Prime j) = j * Nat.pi x - 2 * j + Nat.pi (Nat.nth Nat.Prime j) := by ring
      exact Nat.lt_of_lt_of_le h₂₁ (Nat.le_of_lt_sub2 h₂₂ h₂₁)
    have h₂₃ : Nat.pi (x - Nat.nth Nat.Prime j) ≥ 1 := by
      have h₂₄ : x > Nat.nth Nat.Prime j := h₁₅
      exact Nat.pi_pos_of_gt h₂₄
    have h₂₅ : ∃ y < x, j * Nat.pi x < j * Nat.pi y + Nat.pi (x - y) := by
      existi x - Nat.nth Nat.Prime j
      have h₂₆ : x - Nat.nth Nat.Prime j < x := Nat.sub_lt_self Nat.nth Nat.Prime j
      exact h₇ x hx hnp hpi
    exact h₂₅
  exact h₃ hx hnp hpi
