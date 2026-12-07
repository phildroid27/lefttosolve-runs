import OMAStatements.S_mo_152689

theorem OMA.solution : type_of% @OMA.S_mo_152689.main := by
  have h_main : ∃ (K : ℕ), 0 < K ∧ ∀ (a : ℕ → ℤ), (∀ (n k : ℕ), 1 ≤ k → k ≤ K → ∃ (m : ℤ), ∑ i in Finset.range k, a (n + i) = k * m ^ 2) → ∀ (n : ℕ), a n = a 0 := by sorry
  sorry
