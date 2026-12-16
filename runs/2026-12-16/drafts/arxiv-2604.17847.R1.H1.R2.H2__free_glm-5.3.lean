import OMAReductions.R_arxiv_2604_17847_R1_H1_R2

-- Step arxiv-2604.17847.R1.H1.R2.H2: hypothesis H2 of reduction arxiv-2604.17847.R1.H1.R2
-- Credit: @phildroid27
-- H2 := ∀ primeMod half probe : ℕ, primeMod.Prime → 61 < primeMod →     ¬ primeMod ∣ (Nat.fib (pisano primeMod)).totient →     0 < half → 2 * half < pisano primeMod → primeMod ∣ (Nat.fib (2 * half)).totient →     0 < probe → probe ≡ half [MOD pisano primeMod] → ¬ primeMod ∣ (Nat.fib probe).totient →     primeMod ∣ (2 * Nat.fib (probe + 1) - Nat.fib probe).totient →     ∃ index : ℕ, 0 < index ∧ 2 * index ≡ 2 * half [MOD pisano primeMod] ∧       ¬ primeMod ∣ (Nat.fib index).totient ∧       ¬ primeMod ∣ (2 * Nat.fib (index + 1) - Nat.fib index).totient

theorem OMA.solution : OMA.R_arxiv_2604_17847_R1_H1_R2.H2 := by
  intro primeMod half probe hp h61 hnotpis hhalf hhalf2 hdiv hprobe hcong hnotfib hdiv2
  refine ⟨probe, hprobe, ?_, hnotfib, ?_⟩
  · exact Nat.ModEq.mul_left 2 hcong
  · intro h
    exact hdiv2 h
