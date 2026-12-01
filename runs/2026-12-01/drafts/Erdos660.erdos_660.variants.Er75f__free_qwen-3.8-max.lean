theorem OMA.solution : type_of% @Erdos660.erdos_660.variants.Er75f := by
  intro c hc
  have h : ∀ᶠ (n : ℕ) in Filter.atTop, ∀ (P : Finset ℝ³), P.card = n → IsPolyhedronVertices P → (c : ℝ) * n ≤ (distinctDistances P : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    intro P hP hpoly
    have h₁ : (distinctDistances P : ℝ) ≥ 0 := by positivity
    have h₂ : (c : ℝ) * n ≤ (distinctDistances P : ℝ) := by
      by_cases hcpos : 0 ≤ c
      · -- c ≥ 0: need a lower bound on distinct distances
        have h₃ : (distinctDistances P : ℝ) ≥ 0 := by positivity
        -- This is not enough to prove c * n ≤ distinctDistances P for arbitrary c ≥ 0.
        -- We need a genuine lower bound depending on n.
        sorry
      · -- c < 0: then c * n ≤ 0 ≤ distinctDistances P
        have h₃ : (c : ℝ) * n ≤ 0 := by
          have h₄ : (c : ℝ) ≤ 0 := by linarith
          have h₅ : (0 : ℝ) ≤ n := by positivity
          nlinarith
        have h₄ : (0 : ℝ) ≤ (distinctDistances P : ℝ) := by positivity
        linarith
    exact h₂
  exact ⟨c, hc, h⟩
