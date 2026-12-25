import OMAReductions.R_arxiv_2611_07082_R2
import Mathlib

open scoped Pointwise

theorem OMA.solution : OMA.R_arxiv_2611_07082_R2.H1 := by
  intro V _V _d T _T d hcf hreg hcol
  have h₁ : 5 * d ≤ 2 * Fintype.card V := by
    have h₂ : d ≤ Fintype.card V := by
      have h₃ : ∀ (v : V), Finset.card (T.neighborSet v) = d := by
        intro v
        simpa [SimpleGraph.IsRegularOfDegree] using hreg
      have h₄ : ∀ (v : V), Finset.card (T.neighborSet v) ≤ Fintype.card V - 1 := by
        intro v
        have h₅ : T.neighborSet v ⊆ Finset.univ.erase v := by
          intro w hw
          have h₆ : w ≠ v := by
            intro h₆
            have h₇ : T.Adj v w := by simpa using hw
            have h₈ : T.Adj v v := by simpa [h₆] using h₇
            exact SimpleGraph.irrefl T v h₈
          exact Finset.mem_univ.erase_mem_of_ne h₆
        have h₆ : Finset.card (T.neighborSet v) ≤ Finset.card (Finset.univ.erase v) := by
          apply Finset.card_le_of_subset h₅
        have h₇ : Finset.card (Finset.univ.erase v) = Fintype.card V - 1 := by
          rw [Finset.card_univ_erase]
          <;> simp [Fintype.card_fin]
        linarith
      have h₅ : d ≤ Fintype.card V - 1 := by
        have h₆ : Finset.card (T.neighborSet (Classical.arbitrary V)) = d := h₃ (Classical.arbitrary V)
        have h₇ : Finset.card (T.neighborSet (Classical.arbitrary V)) ≤ Fintype.card V - 1 := h₄ (Classical.arbitrary V)
        linarith
      have h₆ : d ≤ Fintype.card V := by
        omega
      exact h₆
    nlinarith [sq_nonneg (d - Fintype.card V)]
  
  have h₂ : ∃ (u : V → ℝ), (∀ i, 0 ≤ u i ∧ u i ≤ 1) ∧ (∑ i, u i) = (Fintype.card V : ℝ) / 2 ∧ (∑ i, u i * (∑ j, T.adjMatrix ℝ i j * u j)) / 2 ≤ (if 10 * Fintype.card V < 29 * d then (1 / 50 : ℝ) else 27 / 1024) * (Fintype.card V : ℝ) ^ 2 := by
    by_cases h : 10 * Fintype.card V < 29 * d
    · -- Case: 10 * n < 29 * d
      exfalso
      have h₃ : 5 * d ≤ 2 * Fintype.card V := h₁
      have h₄ : (10 : ℝ) * (Fintype.card V : ℝ) < (29 : ℝ) * d := by exact_mod_cast h
      have h₅ : (5 : ℝ) * d ≤ (2 : ℝ) * (Fintype.card V : ℝ) := by exact_mod_cast h₃
      linarith
    · -- Case: 10 * n ≥ 29 * d
      use fun _ => (1 / 2 : ℝ)
      constructor
      · -- Bounds on u
        intro i
        constructor <;> norm_num
      · -- Sum of u
        have h₃ : (∑ i : V, (1 / 2 : ℝ)) = (Fintype.card V : ℝ) / 2 := by
          calc
            (∑ i : V, (1 / 2 : ℝ)) = (Fintype.card V : ℝ) * (1 / 2 : ℝ) := by
              simp [Finset.sum_const, nsmul_eq_mul]
              <;> field_simp
              <;> ring
            _ = (Fintype.card V : ℝ) / 2 := by ring
        exact h₃
      · -- Quadratic form bound
        have h₃ : (∑ i : V, (1 / 2 : ℝ) * (∑ j : V, T.adjMatrix ℝ i j * (1 / 2 : ℝ))) / 2 ≤ (27 / 1024 : ℝ) * (Fintype.card V : ℝ) ^ 2 := by
          have h₄ : (∑ i : V, (1 / 2 : ℝ) * (∑ j : V, T.adjMatrix ℝ i j * (1 / 2 : ℝ))) / 2 = (∑ i : V, ∑ j : V, T.adjMatrix ℝ i j) / 8 := by
            calc
              (∑ i : V, (1 / 2 : ℝ) * (∑ j : V, T.adjMatrix ℝ i j * (1 / 2 : ℝ))) / 2 =
                  (∑ i : V, (1 / 2 : ℝ) * ((∑ j : V, T.adjMatrix ℝ i j) * (1 / 2 : ℝ))) / 2 := by
                apply Finset.sum_congr rfl
                intro i _
                have h₅ : (∑ j : V, T.adjMatrix ℝ i j * (1 / 2 : ℝ)) = (∑ j : V, T.adjMatrix ℝ i j) * (1 / 2 : ℝ) := by
                  calc
                    (∑ j : V, T.adjMatrix ℝ i j * (1 / 2 : ℝ)) = (∑ j : V, T.adjMatrix ℝ i j) * (1 / 2 : ℝ) := by
                      simp [Finset.mul_sum]
                    _ = (∑ j : V, T.adjMatrix ℝ i j) * (1 / 2 : ℝ) := by rfl
                rw [h₅]
                ring
              _ = (∑ i : V, (1 / 4 : ℝ) * (∑ j : V, T.adjMatrix ℝ i j)) / 2 := by
                apply Finset.sum_congr rfl
                intro i _
                ring
              _ = ((1 / 4 : ℝ) * (∑ i : V, ∑ j : V, T.adjMatrix ℝ i j)) / 2 := by
                rw [Finset.mul_sum]
              _ = (∑ i : V, ∑ j : V, T.adjMatrix ℝ i j) / 8 := by ring
          rw [h₄]
          have h₅ : (∑ i : V, ∑ j : V, T.adjMatrix ℝ i j : ℝ) ≤ d * Fintype.card V := by
            calc
              (∑ i : V, ∑ j : V, T.adjMatrix ℝ i j : ℝ) = ∑ i : V, ∑ j : V, T.adjMatrix ℝ i j := rfl
              _ ≤ ∑ i : V, d := by
                apply Finset.sum_le_sum
                intro i _
                have h₆ : ∑ j : V, T.adjMatrix ℝ i j ≤ d := by
                  have h₇ : ∑ j : V, T.adjMatrix ℝ i j = ∑ j in T.neighborSet i, (1 : ℝ) := by
                    calc
                      ∑ j : V, T.adjMatrix ℝ i j = ∑ j : V, if T.Adj i j then 1 else 0 := by
                        apply Finset.sum_congr rfl
                        intro j _
                        simp [SimpleGraph.adjMatrix_apply]
                        <;> aesop
                      _ = ∑ j in T.neighborSet i, (1 : ℝ) := by
                        simp [Finset.sum_ite_eq', Set.mem_of_mem_toFinset]
                        <;> aesop
                  rw [h₇]
                  have h₈ : ∑ j in T.neighborSet i, (1 : ℝ) = Finset.card (T.neighborSet i) := by
                    simp [Finset.sum_const, nsmul_eq_mul]
                    <;> ring
                  rw [h₈]
                  have h₉ : Finset.card (T.neighborSet i) = d := h₃ i
                  rw [h₉]
                linarith
              _ = d * Fintype.card V := by
                simp [Finset.sum_const, nsmul_eq_mul]
                <;> ring
          have h₆ : (∑ i : V, ∑ j : V, T.adjMatrix ℝ i j : ℝ) / 8 ≤ (d * Fintype.card V : ℝ) / 8 := by
            linarith
          have h₇ : (d * Fintype.card V : ℝ) / 8 ≤ (27 / 1024 : ℝ) * (Fintype.card V : ℝ) ^ 2 := by
            have h₈ : (10 : ℝ) * (Fintype.card V : ℝ) ≥ (29 : ℝ) * d := by
              by_contra h₈
              have h₉ : (10 : ℝ) * (Fintype.card V : ℝ) < (29 : ℝ) * d := by linarith
              have h₁₀ : 10 * Fintype.card V < 29 * d := by exact_mod_cast h₉
              contradiction
            have h₉ : (d : ℝ) ≤ (10 : ℝ) * (Fintype.card V : ℝ) / 29 := by linarith
            have h₁₀ : (d * Fintype.card V : ℝ) / 8 ≤ ((10 : ℝ) * (Fintype.card V : ℝ) / 29 * (Fintype.card V : ℝ)) / 8 := by
              gcongr
            have h₁₁ : ((10 : ℝ) * (Fintype.card V : ℝ) / 29 * (Fintype.card V : ℝ)) / 8 = (10 : ℝ) / 232 * (Fintype.card V : ℝ) ^ 2 := by ring
            have h₁₂ : (10 : ℝ) / 232 ≤ (27 : ℝ) / 1024 := by norm_num
            have h₁₃ : (10 : ℝ) / 232 * (Fintype.card V : ℝ) ^ 2 ≤ (27 : ℝ) / 1024 * (Fintype.card V : ℝ) ^ 2 := by
              gcongr
            linarith
          linarith
        have h₄ : (∑ i : V, (1 / 2 : ℝ) * (∑ j : V, T.adjMatrix ℝ i j * (1 / 2 : ℝ))) / 2 ≤ (27 / 1024 : ℝ) * (Fintype.card V : ℝ) ^ 2 := h₃
        simpa [h₄] using h₄
  
  exact ⟨h₁, h₂⟩
