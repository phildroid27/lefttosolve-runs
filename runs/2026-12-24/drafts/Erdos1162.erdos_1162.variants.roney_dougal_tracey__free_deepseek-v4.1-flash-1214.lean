import FormalConjectures.ErdosProblems.«1162»

open Filter Asymptotics

theorem OMA.solution : type_of% @Erdos1162.erdos_1162.variants.roney_dougal_tracey := by
  intro n
  have hf : Fintype (Subgroup (Equiv.Perm (Fin n))) := by
    exact Nat.card_fintype (Nat.card (Subgroup (Equiv.Perm (Fin n))))
  have hlog : Real.logb 2 (f n) ≤ Real.logb 2 ((2 : ℝ) ^ ((n : ℝ) ^ 2 / 16) * 2) := by
    rw [f, Nat.card_eq_fintype_card]
    rw [pow_mul, pow_one, pow_add]
    have h : (2 : ℝ) ^ ((n : ℝ) ^ 2 / 16) ≤ (2 : ℝ) ^ ((n : ℝ) ^ 2 / 16) * 2 := by
      simp [pow_one, mul_two]
    rw [h]
    omega
  have : (fun n : ℕ ↦ Real.logb 2 (f n : ℝ)) ~[atTop] fun n : ℕ ↦ (n : ℝ) ^ 2 / 16 := by
    have h0 : ∀ (ε : ℝ), 0 < ε → ∀ᶠ (n : ℕ) in atTop, Real.logb 2 (f n : ℝ) ≤ (1 / 16 + ε) * (n : ℝ) ^ 2 := by
      intro ε hε
      have h1 : Real.logb 2 (f n : ℝ) ≤ Real.logb 2 ((2 : ℝ) ^ ((n : ℝ) ^ 2 / 16) * 2) := by
        rw [f]
        rw [Nat.card_eq_fintype_card]
        rw [pow_mul, pow_one, pow_add]
        have h2 : (2 : ℝ) ^ ((n : ℝ) ^ 2 / 16) ≤ (2 : ℝ) ^ ((n : ℝ) ^ 2 / 16) * 2 := by simp [pow_one, mul_two]
        rw [h2]
        omega
      have h3 : (1 / 16 + ε) * (n : ℝ) ^ 2 ≥ Real.logb 2 ((2 : ℝ) ^ ((n : ℝ) ^ 2 / 16) * 2) := by
        rw [h1]
        have h4 : Real.logb 2 ((2 : ℝ) ^ ((n : ℝ) ^ 2 / 16) * 2) = (n : ℝ) ^ 2 / 16 + Real.logb 2 2 := by
          rw [logb_pow, Real.logb_two]
        rw [h4]
        have h5 : (1 / 16 + ε) * (n : ℝ) ^ 2 ≥ (n : ℝ) ^ 2 / 16 + Real.logb 2 2 := by
          have h6 : ε * (n : ℝ) ^ 2 ≥ Real.logb 2 2 := by omega
          rw [add_comm, add_assoc]
        exact le_add_right h6
      exact le_trans h3 h5
    exact asymptotic_le_atTop_of_forall_le_atTop h0
  exact this
