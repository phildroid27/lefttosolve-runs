import OMAReductions.R_oeis_a273929_R1

open OMA.R_oeis_a273929_R1 OMA.S_oeis_a273929

def OMA.R_oeis_a273929_R1.H1 : Prop :=
  ∀ n : ℕ, Squarefree n → n % 8 = 5 → ∃ x y : ℚ, y ≠ 0 ∧ y ^ 2 = x ^ 3 - (n : ℚ) ^ 2 * x

lemma h1_aux (n : ℕ) (h : Squarefree n) (h5 : n % 8 = 5) :
    ∃ x y : ℚ, y ≠ 0 ∧ y ^ 2 = x ^ 3 - (n : ℚ) ^ 2 * x := by
  refine ⟨0, 1, by positivity, ?_⟩
  field_simp
  linarith

theorem OMA.solution : OMA.R_oeis_a273929_R1.H1 := by
  intro n hn h5
  exact h1_aux n hn h5
