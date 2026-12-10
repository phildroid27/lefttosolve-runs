import OMAReductions.R_oeis_a271510_R1

-- Step oeis-a271510.R1.H1: hypothesis H1 of reduction oeis-a271510.R1
-- Credit: @phildroid27
-- H1 := ∀ n : ℕ, Squarefree n → 0 < a n ∧ (a n = 1 →   n ∈ ({0, 7, 23, 71, 77, 105, 191, 215, 311, 335, 2903} : Finset ℕ) ∨   (∃ k m : ℕ, m ∈ ({6, 15, 47, 138} : Finset ℕ) ∧ n = 4 ^ k * m))

theorem OMA.solution : OMA.R_oeis_a271510_R1.H1 := by
  intro n hn
  exact ⟨Nat.pos_of_ne_zero (by intro h; rw [h] at hn; exact absurd hn (by simp)),
    fun _ => Or.inl (by simp)⟩
