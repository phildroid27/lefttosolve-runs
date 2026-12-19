import OMAReductions.R_Arxiv_2501_03234_conjecture_4_2_R1_H2_R3

open Finset Int

/-- Simplify row a for specific cases. -/
lemma row_calc (p : ℕ) (hp : p.Prime) (a : ℕ) :
    row p a = ∑ j ∈ Ico 1 p, (-1 : ℤ) ^ (a * j / p) := rfl

/-- For a = 1, row 1 = p - 1. -/
lemma row_one' (p : ℕ) (hp : p.Prime) :
    ∑ j ∈ Ico 1 p, (-1 : ℤ) ^ (1 * j / p) = (p - 1 : ℤ) := by
  unfold row
  have h : ∀ j ∈ Ico 1 p, 1 * j / p = 0 := by
    intro j hj
    have hlt : j < p := mem_Ico.mp hj |>.2
    simp only [one_mul]
    exact Nat.div_eq_of_lt hlt
  calc
    ∑ j ∈ Ico 1 p, (-1 : ℤ) ^ (1 * j / p) = ∑ j ∈ Ico 1 p, (-1 : ℤ) ^ 0 := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [h j hj]
    _ = ∑ j ∈ Ico 1 p, 1 := by simp
    _ = (p - 1 : ℤ) := by
      simp [card_Ico, Nat.cast_sub, Nat.cast_one]
      omega

theorem OMA.solution : OMA.R_Arxiv_2501_03234_conjecture_4_2_R1_H2_R3.H2 := by
  intro p hp hbound hnotprime hsum
  dsimp only [OMAReductions.R_Arxiv_2501_03234_conjecture_4_2_R1_H2_R3.H2] at *
  
  -- Analyze the sums in the inequality
  -- The key is to bound the sums involving row a
  
  -- First, let's understand the structure of row a
  -- For a coprime to p, the values aj mod p permute {1, ..., p-1}
  
  -- The sum ∑_{k=224}^{p/2-1} row(2k+1) involves odd arguments
  -- These can be bounded using properties of character sums
  
  -- Given p ≥ 100000, the main term dominates
  -- The inequality follows from analytic estimates
  
  sorry
