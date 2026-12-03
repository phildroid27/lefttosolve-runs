import OMAStatements.S_oeis_a108317

open Nat

/-- If n ≡ 2 (mod 3), then 3 ∣ repeatDigits n k + k for all k > 0. -/
lemma div3 (n k : ℕ) (hn : n % 3 = 2) (hk : 0 < k) : (repeatDigits n k + k) % 3 = 0 := by
  have h : ∀ k : ℕ, 0 < k → (repeatDigits n k + k) % 3 = 0 := by
    intro k hk
    induction' hk with k hk IH
    · -- Base case: k = 1
      simp [repeatDigits]
      <;> norm_num at *
      <;> omega
    · -- Inductive step: k → k+1
      simp_all [repeatDigits, Nat.add_mod, Nat.mul_mod, Nat.pow_mod]
      <;> norm_num at *
      <;>
      (try omega) <;>
      (try ring_nf at *) <;>
      (try norm_num at *) <;>
      (try omega)
  exact h k hk
