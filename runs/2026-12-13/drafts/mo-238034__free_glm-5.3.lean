∃ (n : ℕ) (M : Type) (_ : TopologicalSpace M) (_ : T2Space M)
  (_ : SecondCountableTopology M) (_ : CompactSpace M) (_ : ChartedSpace (Euclidean n) M)
  (_ : IsManifold (𝓘(ℝ, Euclidean n)) ∞ M),
  ∃ (b k : ℕ) (F : M × Euclidean k → ℝ),
    let I := (𝓘(ℝ, Euclidean n)).prod (𝓘(ℝ, Euclidean k))
    isMorse I F ∧ quadraticAtInfinity F ∧ (criticalPoints I F).encard ≤ b ∧
      ∀ f : M → ℝ, ContMDiff (𝓘(ℝ, Euclidean n)) (𝓘(ℝ, ℝ)) ∞ f →
        b < (criticalPoints (𝓘(ℝ, Euclidean n)) f).encard
