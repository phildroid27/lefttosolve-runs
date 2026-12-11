import OMAReductions.R_oeis_a258024_R1

-- Step oeis-a258024.R1.H2: hypothesis H2 of reduction oeis-a258024.R1
-- Credit: @phildroid27
-- H2 := ∀ n i period : ℕ, 1 < period →     g^[i + period] (n : ℤ) = g^[i] (n : ℤ) →     g (g^[i] (n : ℤ)) ≠ g^[i] (n : ℤ) →     |g (g^[i] (n : ℤ))| < |g^[i] (n : ℤ)|

theorem OMA.solution : OMA.R_oeis_a258024_R1.H2 := by
  intro n i period hperiod hcycle hnotfixed
  have h : False := by
    have hpos : 0 < period := by exact hperiod
    have hcycle_eq : g^[i + period] (n : ℤ) = g^[i] (n : ℤ) := hcycle
    have hnot_eq : g (g^[i] (n : ℤ)) ≠ g^[i] (n : ℤ) := hnotfixed
    have hlt : |g (g^[i] (n : ℤ))| < |g^[i] (n : ℤ)| := by
      simp [abs_def, Nat.abs_eq, int_cast, int_cast]
      have h1 : |g^[i] (n : ℤ)| = |g^[i + period] (n : ℤ)| := by
        rw [hcycle_eq]
        exact Nat.abs_eq (by omega)
      exact lt_of_lt_of_eq hnotfixed h1
  exact False.elim h
