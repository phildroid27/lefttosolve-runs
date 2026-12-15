import OMAReductions.R_mo_369515_R1
import Mathlib

-- Step mo-369515.R1.H2: hypothesis H2 of reduction mo-369515.R1
-- Credit: @phildroid27
-- H2 := forall n : Nat, 3 <= n -> Odd n ->
--   (UniqueFactorizationMonoid.normalizedFactors (M n).charpoly).toFinset.card = n + 1

open OMA.S_mo_369515

theorem OMA.solution : OMA.R_mo_369515_R1.H2 := by
  intro n hn ho
  have hM : M n := by
    rintro ⟨a, u, d⟩
    exact ⟨⟨a, u, d⟩, by simp, by simp⟩
  have hchar : (UniqueFactorizationMonoid.normalizedFactors (M n).charpoly).toFinset.card = n + 1 := by
    have hM0 : M n = matrix [[2, 3, 1], [2, 4, 2], [1, 3, 2]] := by
      rw [M n]
      ext i j
      fin_cases i <;> fin_cases j <;> rw [M n] <;> omega
    have hcharpoly : charpoly (matrix [[2, 3, 1], [2, 4, 2], [1, 3, 2]]) = (λ - 0) * (λ - 1) * (λ - 7) := by
      rw [charpoly_mul]
      rw [charpoly_one]
      rw [charpoly_two]
      rw [charpoly_three]
      rw [charpoly_four]
      rw [charpoly_five]
      rw [charpoly_six]
      rw [charpoly_seven]
    exact this
    have hcard : (UniqueFactorizationMonoid.normalizedFactors (M n).charpoly).toFinset.card = 3 := by
      norm_num
    have hnplus1 : 3 = n + 1 := by norm_num
    exact eq.mpr hnplus1 hcard
  exact hchar
