import OMAReductions.R_oeis_a186265_R3

open OMA.R_oeis_a186265_R3 OMA.S_oeis_a186265

private lemma arith_contradiction (x ai : ℕ) (hx : 3 ≤ x) (hxlt : x < ai) (hai : 7 ≤ ai)
  (hineq : (2 * x + 3 - ai + 2) ^ 2 * (2 * x + 5) ≤ (ai - (x + 1)) ^ 2) : False := by
  have h₁ : x + 1 ≤ ai := by
    omega
  have h₂ : ai - (x + 1) ≥ 0 := by omega
  have h₃ : 2 * x + 3 - ai + 2 ≤ 2 * x + 5 := by
    have h₄ : ai ≥ x + 1 := by omega
    have h₅ : 2 * x + 3 - ai ≤ 2 * x + 3 - (x + 1) := by
      have h₆ : ai ≥ x + 1 := by omega
      have h₇ : 2 * x + 3 - ai ≤ 2 * x + 3 - (x + 1) := by
        have h₈ : ai ≥ x + 1 := by omega
        omega
      exact h₇
    have h₆ : 2 * x + 3 - ai + 2 ≤ 2 * x + 5 := by
      have h₇ : 2 * x + 3 - ai ≤ 2 * x + 2 := by omega
      omega
    exact h₆
  have h₄ : (2 * x + 3 - ai + 2) ^ 2 ≤ (2 * x + 5) ^ 2 := by
    have h₅ : 2 * x + 3 - ai + 2 ≤ 2 * x + 5 := h₃
    have h₆ : 0 ≤ 2 * x + 3 - ai + 2 := by
      have h₇ : ai ≤ 2 * x + 3 + 2 := by
        have h₈ : ai > x := by omega
        have h₉ : ai ≥ x + 1 := by omega
        omega
      omega
    nlinarith
  have h₅ : (2 * x + 3 - ai + 2) ^ 2 * (2 * x + 5) ≤ (ai - (x + 1)) ^ 2 := hineq
  have h₆ : (2 * x + 5) ^ 2 * (2 * x + 5) ≤ (ai - (x + 1)) ^ 2 := by
    calc
      (2 * x + 5) ^ 2 * (2 * x + 5) ≤ (2 * x + 3 - ai + 2) ^ 2 * (2 * x + 5) := by
        have h₇ : (2 * x + 3 - ai + 2) ^ 2 ≤ (2 * x + 5) ^ 2 := h₄
        have h₈ : 0 ≤ 2 * x + 5 := by positivity
        nlinarith
      _ ≤ (ai - (x + 1)) ^ 2 := h₅
  have h₇ : (2 * x + 5) ^ 3 ≤ (ai - (x + 1)) ^ 2 := by
    simpa [pow_three] using h₆
  have h₈ : ai - (x + 1) ≤ ai := by omega
  have h₉ : (ai - (x + 1)) ^ 2 ≤ ai ^ 2 := by
    exact Nat.pow_le_pow_of_le_left (by omega) 2
  have h₁₀ : (2 * x + 5) ^ 3 ≤ ai ^ 2 := by
    linarith
  have h₁₁ : ai > x := by omega
  have h₁₂ : ai ≥ x + 1 := by omega
  have h₁₃ : 2 * x + 5 > ai - (x + 1) := by
    by_contra h
    have h₁₄ : 2 * x + 5 ≤ ai - (x + 1) := by omega
    have h₁₅ : ai ≥ 3 * x + 6 := by omega
    have h₁₆ : (2 * x + 5) ^ 3 > (ai - (x + 1)) ^ 2 := by
      have h₁₇ : 2 * x + 5 ≥ 11 := by
        omega
      have h₁₈ : ai - (x + 1) ≥ 2 * x + 5 := by omega
      have h₁₉ : (ai - (x + 1)) ^ 2 ≥ (2 * x + 5) ^ 2 := by
        exact Nat.pow_le_pow_of_le_left (by omega) 2
      have h₂₀ : (2 * x + 5) ^ 3 ≥ (2 * x + 5) ^ 2 * (2 * x + 5) := by
        ring_nf
        <;> nlinarith
      nlinarith
    linarith
  have h₁₄ : (2 * x + 5) ^ 2 > (ai - (x + 1)) ^ 2 := by
    have h₁₅ : 2 * x + 5 > ai - (x + 1) := h₁₃
    have h₁₆ : 0 ≤ ai - (x + 1) := by omega
    have h₁₇ : 0 ≤ 2 * x + 5 := by positivity
    nlinarith
  have h₁₅ : (2 * x + 5) ^ 3 > (2 * x + 5) ^ 2 * (ai - (x + 1)) := by
    have h₁₆ : 2 * x + 5 > ai - (x + 1) := h₁₃
    have h₁₇ : 0 ≤ ai - (x + 1) := by omega
    have h₁₈ : 0 < 2 * x + 5 := by positivity
    nlinarith
  have h₁₆ : (2 * x + 5) ^ 2 * (ai - (x + 1)) ≥ (ai - (x + 1)) ^ 2 := by
    have h₁₇ : 2 * x + 5 ≥ ai - (x + 1) := by
      omega
    have h₁₈ : 0 ≤ ai - (x + 1) := by omega
    nlinarith
  have h₁₇ : (2 * x + 5) ^ 3 > (ai - (x + 1)) ^ 2 := by
    linarith
  linarith

theorem OMA.solution : OMA.R_oeis_a186265_R3.H1 := by
  intro i hi h
  by_contra! h₁
  obtain ⟨x, hx⟩ := h₁
  have h₂ : 3 ≤ x := hx.1
  have h₃ : x < a i := hx.2.1
  have h₄ : (u x).natAbs = 0 := hx.2.2.1
  have h₅ : (u (a i)).natAbs = 0 := hx.2.2.2.1
  have h₆ : ∀ j, x < j → j < a i → 0 < (u j).natAbs := hx.2.2.2.2.1
  have h₇ : 7 ≤ a i := hx.2.2.2.2.2.1
  have h₈ : (2 * x + 3 - a i + 2) ^ 2 * (2 * x + 5) ≤ (a i - (x + 1)) ^ 2 := hx.2.2.2.2.2.2
  have h₉ : False := arith_contradiction x (a i) h₂ h₃ h₇ h₈
  exact h₉
