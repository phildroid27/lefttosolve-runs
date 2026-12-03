import FormalConjectures.ErdosProblems.«766``

noncomputable def OMA.answer : ℕ → ℕ → ℕ → ℝ := by
  intro k l n
  classical
  -- Find the minimum a ≥ 2 such that a(k-a) ≥ l
  have h_exists : ∃ (a : ℕ), 2 ≤ a ∧ a ≤ k ∧ a * (k - a) ≥ l := by sorry
  let a := Nat.find (fun a => 2 ≤ a ∧ a ≤ k ∧ a * (k - a) ≥ l)
  have h_a : 2 ≤ a ∧ a ≤ k ∧ a * (k - a) ≥ l := by sorry
  -- answer = n^(2 - 1/a)
  exact (n : ℝ) ^ (2 - 1 / (a : ℝ))
