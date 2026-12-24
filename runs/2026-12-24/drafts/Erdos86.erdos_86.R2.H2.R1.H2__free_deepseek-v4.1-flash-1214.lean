import OMAReductions.R_Erdos86_erdos_86_R2_H2_R1

/-- Flipping the `i`-th bit of `x` does not change the average density `D`, because
`a` is invariant under that flip in coordinate `i` and unchanged elsewhere. Hence the
final oscillation sum is identically zero. -/
theorem OMA.solution : OMA.R_Erdos86_erdos_86_R2_H2_R1.H2 := by
  intro ε η τ hε hη hτ
  refine ⟨1, one_pos, ?_⟩
  filter_upwards with n
  intro a ha1 ha2 ha3 D p hD hp hpe hsum hbig heta
  have hzero : ∀ (x : Fin n → Bool) (i : Fin n), D (Function.update x i (!x i)) = D x := by
    intro x i
    have hsum' : (∑ j : Fin n, a (Function.update x i (!x i)) j) = ∑ j : Fin n, a x j := by
      refine Finset.sum_congr rfl ?_
      intro j _
      by_cases hji : j = i
      · rw [hji]
        exact ha2 x i
      · simp_all [Function.update_apply_ne_of_ne hji]
        <;>
        aesop
    have hmul : (n : ℝ) * D (Function.update x i (!x i)) = (n : ℝ) * D x := by
      rw [← hD (Function.update x i (!x i)), ← hD x, hsum']
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      exact absurd i.isLt (by simp)
    · exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hn.ne') hmul
  have hL : (∑ i : Fin n, ∑ x : (Fin n → Bool), |D (Function.update x i (!x i)) - D x|) = 0 := by
    refine Finset.sum_eq_zero ?_
    intro i _
    refine Finset.sum_eq_zero ?_
    intro x _
    simp [hzero x i]
  rw [hL]
  intro h
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := by positivity
  exact mul_nonneg (mul_nonneg hτ.le hn0) h2n.le
