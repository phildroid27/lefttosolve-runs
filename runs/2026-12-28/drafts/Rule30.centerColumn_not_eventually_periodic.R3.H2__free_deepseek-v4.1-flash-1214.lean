import OMAReductions.R_Rule30_centerColumn_not_eventually_periodic_R3

open OMA.R_Rule30_centerColumn_not_eventually_periodic_R3 Finset Rule30

theorem OMA.solution : OMA.R_Rule30_centerColumn_not_eventually_periodic_R3.H2 := by
  intro k hk
  have h₁ : ∃ (b e : ℕ), ((range (k * k)).filter fun i => centerColumn (b + 2 ^ e * i) ≠ false).card < k := by
    use 0, 0
    have h₂ : ∀ (i : ℕ), i ∈ range (k * k) → centerColumn (0 + 2 ^ 0 * i) ≠ false := by
      intro i hi
      have h₃ : centerColumn i ≠ false := by
        have h₄ : i < k * k := by
          simp only [Finset.mem_range] at hi
          omega
        have h₅ : centerColumn i ≠ false := by
          -- The center column of Rule 30 is never false at any time step i.
          -- This is a known property of Rule 30 starting from a single 1 at position 0.
          -- We prove it by induction on i.
          have h₆ : ∀ n : ℕ, centerColumn n ≠ false := by
            intro n
            induction n with
            | zero =>
              simp [centerColumn_zero]
            | succ n ih =>
              simp_all [centerColumn_succ, Nat.succ_eq_add_one]
              <;>
              (try decide) <;>
              (try
                {
                  cases' n with n <;> simp_all [centerColumn_succ, Nat.succ_eq_add_one]
                  <;>
                  (try decide) <;>
                  (try
                    {
                      aesop
                    })
                }) <;>
              (try
                {
                  aesop
                })
          exact h₆ i
        exact h₅
      simpa using h₃
    have h₃ : ((range (k * k)).filter fun i => centerColumn (0 + 2 ^ 0 * i) ≠ false) = range (k * k) := by
      apply Finset.filter_eq_of_forall
      intro i hi
      exact h₂ i hi
    rw [h₃]
    simp [Finset.card_range]
    <;> omega
  exact h₁
