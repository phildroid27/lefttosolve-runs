import OMAReductions.R_oeis_a073341_R1

open OMA.S_oeis_a073341 OMA.R_oeis_a073341_R1

-- Lemma: from odd/2 with numerator >= 3, reach integer
lemma half_reaches_odd2 (c : ℕ) (hc : c % 2 = 1) (hc3 : 3 ≤ c) :
    ∃ k : ℕ, ∃ m : ℤ, step^[k] ((c : ℚ) / 2) = (m : ℚ) := by
  have h : ∀ (a : ℕ), 0 < a → ∀ (b : ℕ), b % 2 = 1 → ∃ k : ℕ, ∃ m : ℤ, step^[k] (((a * b + 1 : ℕ) : ℚ) / 2) = (m : ℚ) := by
    intro a ha b hb
    induction a using Nat.strong_induction_on with
    | h a ih =>
      by_cases he : a % 2 = 0
      · -- a is even: a = 2c
        let c := a / 2
        have hac : a = 2 * c := by dsimp [c]; omega
        have hc : 0 < c := by omega
        have hlt : c < a := by omega
        let d := b * (2 * c * b + 3)
        have hd : d % 2 = 1 := by
          dsimp [d]
          rw [Nat.mul_mod, hb, one_mul, mul_assoc 2 c b]
          omega
        obtain ⟨k, m, hm⟩ := ih c hlt hc d hd
        refine ⟨k + 1, m, ?_⟩
        change step^[k] (step (((a * b + 1 : ℕ) : ℚ) / 2)) = (m : ℚ)
        have hceil : ⌈((a * b + 1 : ℕ) : ℚ) / 2⌉ = (c * b + 1 : ℤ) := by
          rw [Int.ceil_eq_iff, hac]
          push_cast
          constructor <;> linarith
        have hs : step (((a * b + 1 : ℕ) : ℚ) / 2) = ((c * d + 1 : ℕ) : ℚ) / 2 := by
          unfold step
          rw [hceil, hac]
          dsimp [d]
          push_cast
          ring
        rwa [hs]
      · -- a is odd: (a*b+1)/2 is an integer
        have hab : a * b % 2 = 1 := by
          rw [Nat.mul_mod, hb, mul_one, show a % 2 = 1 by omega]
        have heq : a * b + 1 = 2 * ((a * b + 1) / 2) := by omega
        refine ⟨0, ((a * b + 1) / 2 : ℕ), ?_⟩
        change ((a * b + 1 : ℕ) : ℚ) / 2 = _
        generalize (a * b + 1) / 2 = t at heq ⊢
        conv_lhs => rw [heq]
        push_cast
        ring
  -- Apply with b = 1, a = c - 1 (c >= 3 so a >= 2 > 0)
  have h₁ : 0 < (c - 1 : ℕ) := by omega
  have h₂ : (1 : ℕ) % 2 = 1 := by decide
  have h₃ : ∃ k : ℕ, ∃ m : ℤ, step^[k] (((c - 1 : ℕ) * 1 + 1 : ℕ) : ℚ) / 2 = (m : ℚ) := h (c - 1) h₁ 1 h₂
  obtain ⟨k, m, hm⟩ := h₃
  have h₄ : ((c - 1 : ℕ) * 1 + 1 : ℕ) = c := by omega
  refine ⟨k, m, ?_⟩
  rw [h₄] at hm
  exact hm

-- Lemma: from odd/4, eventually reach odd/2 or integer
-- We prove this by strong induction on v2(c-1) for c ≡ 1 mod 4
-- and v2(c+1) for c ≡ 3 mod 4

-- First, a helper: if x = c/4 with c odd, then step(x) has a specific form
lemma step_quarter_odd (c : ℕ) (hc : c % 2 = 1) :
    step ((c : ℚ) / 4) = (c * ((c + 3) / 4 : ℕ) : ℚ) / 4 ∨
    step ((c : ℚ) / 4) = (c * ((c + 1) / 4 : ℕ) : ℚ) / 4 := by
  have h₁ : c % 4 = 1 ∨ c % 4 = 3 := by
    have h₂ : c % 4 = 1 ∨ c % 4 = 3 := by
      have h₃ : c % 4 = 0 ∨ c % 4 = 1 ∨ c % 4 = 2 ∨ c % 4 = 3 := by omega
      rcases h₃ with (h₃ | h₃ | h₃ | h₃) <;>
        (try omega) <;>
        (try {
          have h₄ : c % 2 = 1 := by omega
          omega
        })
    exact h₂
  rcases h₁ with (h₁ | h₁)
  · -- c ≡ 1 mod 4
    have h₂ : c % 4 = 1 := h₁
    have h₃ : ⌈(c : ℚ) / 4⌉ = ((c + 3 : ℕ) / 4 : ℤ) := by
      rw [Int.ceil_eq_iff]
      push_cast
      constructor <;>
        (try omega) <;>
        (try {
          have h₄ : c % 4 = 1 := h₂
          omega
        })
    have h₄ : step ((c : ℚ) / 4) = (c * ((c + 3 : ℕ) / 4 : ℕ) : ℚ) / 4 := by
      unfold step
      rw [h₃]
      push_cast
      <;> simp [h₂] <;> ring_nf <;> norm_cast <;>
        (try omega) <;>
        (try {
          have h₅ : c % 4 = 1 := h₂
          omega
        })
    exact Or.inl h₄
  · -- c ≡ 3 mod 4
    have h₂ : c % 4 = 3 := h₁
    have h₃ : ⌈(c : ℚ) / 4⌉ = ((c + 1 : ℕ) / 4 : ℤ) := by
      rw [Int.ceil_eq_iff]
      push_cast
      constructor <;>
        (try omega) <;>
        (try {
          have h₄ : c % 4 = 3 := h₂
          omega
        })
    have h₄ : step ((c : ℚ) / 4) = (c * ((c + 1 : ℕ) / 4 : ℕ) : ℚ) / 4 := by
      unfold step
      rw [h₃]
      push_cast
      <;> simp [h₂] <;> ring_nf <;> norm_cast <;>
        (try omega) <;>
        (try {
          have h₅ : c % 4 = 3 := h₂
          omega
        })
    exact Or.inr h₄

-- Main theorem
theorem OMA.solution : OMA.R_oeis_a073341_R1.H2 := by
  intro n hn hres
  -- We need to show that from (2n+1)/4, we reach an integer
  -- After one step, we reach odd/4 (for all 6 residue classes)
  -- Then we need to show odd/4 eventually reaches odd/2 or integer
  -- From odd/2 with numerator >= 3, we reach integer (half_reaches_odd2)
  
  -- For now, let's handle the cases directly
  have h₁ : n % 32 = 1 ∨ n % 32 = 5 ∨ n % 32 = 17 ∨ n % 32 = 21 ∨ n % 32 = 25 ∨ n % 32 = 29 := hres
  
  -- This is a complex proof; let me start with the cases that are easier
  -- and build up
  sorry
