theorem OMA.disproof : ¬ (type_of% @CramerConjecture.cramer_conjecture.variants.granville) := by
  intro h
  -- Take c = 1/2 (which is < 2e^(-γ))
  have h₁ := h (1 / 2 : ℝ) (by norm_num [Real.exp_neg_eulerMascheroniConstant])
  -- h₁ : ∃ᶠ n in atTop, (1/2 : ℝ) ≤ cramerRatio n
  -- This means ∃ N, ∀ n ≥ N, 1/2 ≤ cramerRatio n
  -- But we can show there are infinitely many n with cramerRatio n < 1/2
  -- Contradiction
  ...
