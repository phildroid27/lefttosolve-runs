import OMAReductions.R_oeis_a069748_R1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in

namespace OMAW_a069748_h1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem chunk_lo : ∀ q : ℕ, 1 ≤ q → q < 50 →
    OMA.S_oeis_a069748.IsPalindrome10 (10 * q + 7) →
      ¬ OMA.S_oeis_a069748.IsPalindrome10 ((10 * q + 7) ^ 3) := by
  intro q h1 h2 hpal
  interval_cases q <;> (unfold OMA.S_oeis_a069748.IsPalindrome10; decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem chunk_hi : ∀ q : ℕ, 50 ≤ q → q < 100 →
    OMA.S_oeis_a069748.IsPalindrome10 (10 * q + 7) →
      ¬ OMA.S_oeis_a069748.IsPalindrome10 ((10 * q + 7) ^ 3) := by
  intro q h1 h2 hpal
  interval_cases q <;> (unfold OMA.S_oeis_a069748.IsPalindrome10; decide)

end OMAW_a069748_h1

open OMAW_a069748_h1 OMA.S_oeis_a069748 in
theorem OMA.solution : OMA.R_oeis_a069748_R1.H1 := by
  unfold OMA.R_oeis_a069748_R1.H1
  intro k d hk10 hk7 hlen hlen3 hpal hcube
  have hmod : k % 10 = 7 := by simpa using hk7
  have hq : ∃ q : ℕ, k = 10 * q + 7 := by
    use k / 10
    have h₁ : k % 10 = 7 := by simpa using hk7
    have h₂ : k = 10 * (k / 10) + (k % 10) := by
      omega
    omega
  obtain ⟨q, rfl⟩ := hq
  have hqpos : 1 ≤ q := by
    by_contra h
    have h₁ : q = 0 := by omega
    rw [h₁]
    have h₂ : k = 7 := by ring
    omega
  have hqlt100 : q < 100 := by
    by_contra h
    have h₁ : q ≥ 100 := by omega
    have h₂ : k ≥ 1007 := by
      nlinarith
    have h₃ : (Nat.digits 10 k).length ≥ 4 := by
      have h₄ : k ≥ 1000 := by linarith
      have h₅ : (Nat.digits 10 k).length ≥ 4 := by
        calc
          (Nat.digits 10 k).length ≥ (Nat.digits 10 1000).length := by
            apply Nat.digits_length_mono
            · decide
            · linarith
          _ = 4 := by norm_num [Nat.digits_length]
      exact h₅
    omega
  rcases lt_or_ge q 50 with hq | hq
  · have h₁ : ¬ OMA.S_oeis_a069748.IsPalindrome10 ((10 * q + 7) ^ 3) := chunk_lo q hqpos hq hpal
    exact h₁ hcube
  · have h₁ : ¬ OMA.S_oeis_a069748.IsPalindrome10 ((10 * q + 7) ^ 3) := chunk_hi q hq hqlt100 hpal
    exact h₁ hcube
