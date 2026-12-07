import OMAReductions.R_OeisA63880_mod_216_of_a_R1_H2_R2

/-- If every exponent of the odd number `d` is even, then `τ(d) = ∏ (e_p + 1)` is odd, and since
every divisor of `d` is odd, `σ(d) ≡ τ(d) ≡ 1 (mod 2)`. But `A d` requires
`σ(d) = 2 · usigma(d)`, which is even. -/

open scoped ArithmeticFunction.sigma

lemma odd_sigma_of_odd_square {t : ℕ} (ho : Odd t) (hs : IsSquare t) :
    Odd (ArithmeticFunction.sigma 1 t) := by
  obtain ⟨r, rfl⟩ := hs
  have hr : r ≠ 0 := by
    rintro rfl
    simp at ho
  have ht : r * r ≠ 0 := mul_ne_zero hr hr
  rw [ArithmeticFunction.sigma_one_apply, Finset.odd_sum_iff_odd_card_odd]
  have hfil : (r * r).divisors.filter (fun x => Odd x) = (r * r).divisors := by
    apply Finset.filter_true_of_mem
    intro d hd
    exact Odd.of_dvd_nat ho (Nat.dvd_of_mem_divisors hd)
  rw [hfil, Nat.card_divisors ht]
  apply Finset.prod_induction _ (fun n => Odd n) (fun a b ha hb => ha.mul hb) odd_one
  intro p _
  rw [Nat.factorization_mul hr hr]
  exact ⟨r.factorization p, by simp; ring⟩

lemma odd_sigma_of_odd_power {p : ℕ} (hp : p.Prime) (hpo : Odd p) (e : ℕ) (he : Even e) :
    Odd (ArithmeticFunction.sigma 1 (p ^ e)) := by
  have h : IsSquare (p ^ e) := by
    obtain ⟨k, rfl⟩ := he
    use p ^ k
    <;> ring_nf
    <;> simp [pow_mul]
  exact odd_sigma_of_odd_square hpo h

lemma H2_core {s : Finset ℕ} (e : ℕ → ℕ) (k : ℕ) (hk : 4 ≤ k)
    (hs : ∀ p ∈ s, p.Prime ∧ Odd p ∧ 2 ^ k - 1 ≤ 3 * p ∧ 2 ≤ e p)
    (heven : ∃ p ∈ s, Even (e p)) (hodd : ∃ p ∈ s, Odd (e p)) :
    (2 ^ k - 1) * (∏ p ∈ s, ∑ i ∈ Finset.range (e p + 1), p ^ i) ≠
      (2 ^ k + 2) * ∏ p ∈ s, (p ^ e p + 1) := by
  intro h
  have h₁ : (2 ^ k - 1 : ℕ) % 2 = 1 := by
    have h₂ : Even (2 ^ k) := by
      have h₃ : 0 < k := by linarith
      exact pow_pos (by norm_num : 0 < 2) h₃ |>.even
    have h₄ : (2 ^ k : ℕ) % 2 = 0 := by
      omega
    omega
  have h₂ : (2 ^ k + 2 : ℕ) % 2 = 0 := by
    have h₃ : (2 ^ k : ℕ) % 2 = 0 := by
      have h₄ : 0 < k := by linarith
      exact pow_pos (by norm_num : 0 < 2) h₄ |>.even
    omega
  -- Parity of the left side
  have h₃ : ((2 ^ k - 1 : ℕ) * (∏ p ∈ s, ∑ i ∈ Finset.range (e p + 1), p ^ i)) % 2 = 1 := by
    have h₄ : (∏ p ∈ s, ∑ i ∈ Finset.range (e p + 1), p ^ i) % 2 = 1 := by
      have h₅ : ∀ p ∈ s, (∑ i ∈ Finset.range (e p + 1), p ^ i) % 2 = 1 := by
        intro p hp
        have h₆ := hs p hp
        have h₇ : p.Prime := h₆.1
        have h₈ : Odd p := h₆.2.1
        have h₉ : 2 ≤ e p := h₆.2.2.2
        have h₁₀ : Even (e p) ∨ Odd (e p) := by
          by_cases h₁₁ : Even (e p)
          · exact Or.inl h₁₁
          · exact Or.inr h₁₁
        cases h₁₀ with
        | inl h₁₁ =>
          have h₁₂ : Odd (ArithmeticFunction.sigma 1 (p ^ e p)) := odd_sigma_of_odd_power p h₇ h₈ (e p) h₁₁
          have h₁₃ : (∑ i ∈ Finset.range (e p + 1), p ^ i) % 2 = 1 := by
            rw [ArithmeticFunction.sigma_one_apply]
            exact h₁₂
          exact h₁₃
        | inr h₁₁ =>
          have h₁₂ : Odd (e p) := h₁₁
          have h₁₃ : (∑ i ∈ Finset.range (e p + 1), p ^ i) % 2 = 1 := by
            have h₁₄ : (∑ i ∈ Finset.range (e p + 1), p ^ i) = ∑ i ∈ Finset.range (e p + 1), (p ^ i : ℕ) := rfl
            rw [h₁₄]
            have h₁₅ : ∀ i ∈ Finset.range (e p + 1), (p ^ i : ℕ) % 2 = 1 := by
              intro i hi
              have h₁₆ : Odd p := h₈
              have h₁₇ : Odd (p ^ i) := by
                exact Nat.odd_pow _ h₁₆
              exact Nat.odd_iff.mp h₁₇
            have h₁₈ : (∑ i ∈ Finset.range (e p + 1), (p ^ i : ℕ)) % 2 = (∑ i ∈ Finset.range (e p + 1), 1) % 2 := by
              apply Finset.sum_congr rfl
              intro i hi
              rw [h₁₅ i hi]
              <;> simp
            rw [h₁₈]
            have h₁₉ : (∑ i ∈ Finset.range (e p + 1), (1 : ℕ)) % 2 = (e p + 1) % 2 := by
              simp [Finset.sum_const, Finset.card_range]
              <;> ring_nf
              <;> omega
            rw [h₁₉]
            have h₂₀ : (e p + 1) % 2 = 0 := by
              have h₂₁ : Odd (e p) := h₁₂
              have h₂₂ : (e p : ℕ) % 2 = 1 := by
                omega
              omega
            omega
          exact h₁₃
      have h₆ : (∏ p ∈ s, ∑ i ∈ Finset.range (e p + 1), p ^ i) % 2 = 1 := by
        calc
          (∏ p ∈ s, ∑ i ∈ Finset.range (e p + 1), p ^ i) % 2 = (∏ p ∈ s, (∑ i ∈ Finset.range (e p + 1), p ^ i) % 2) % 2 := by
            simp [Finset.prod_mod]
          _ = (∏ p ∈ s, 1) % 2 := by
            apply Finset.prod_congr rfl
            intro p hp
            exact h₅ p hp
          _ = 1 % 2 := by
            simp
          _ = 1 := by norm_num
      exact h₆
    have h₅ : (2 ^ k - 1 : ℕ) % 2 = 1 := h₁
    have h₆ : ((2 ^ k - 1 : ℕ) * (∏ p ∈ s, ∑ i ∈ Finset.range (e p + 1), p ^ i)) % 2 = 1 := by
      have h₇ : ((2 ^ k - 1 : ℕ) * (∏ p ∈ s, ∑ i ∈ Finset.range (e p + 1), p ^ i)) % 2 =
          ((2 ^ k - 1 : ℕ) % 2) * ((∏ p ∈ s, ∑ i ∈ Finset.range (e p + 1), p ^ i) % 2) % 2 := by
        simp [Nat.mul_mod]
      rw [h₇]
      simp [h₄, h₅]
      <;> norm_num
    exact h₆
  -- Parity of the right side
  have h₄ : ((2 ^ k + 2 : ℕ) * ∏ p ∈ s, (p ^ e p + 1)) % 2 = 0 := by
    have h₅ : (2 ^ k + 2 : ℕ) % 2 = 0 := h₂
    have h₆ : ((2 ^ k + 2 : ℕ) * ∏ p ∈ s, (p ^ e p + 1)) % 2 = 0 := by
      have h₇ : ((2 ^ k + 2 : ℕ) * ∏ p ∈ s, (p ^ e p + 1)) % 2 =
          ((2 ^ k + 2 : ℕ) % 2) * (∏ p ∈ s, (p ^ e p + 1)) % 2 := by
        simp [Nat.mul_mod]
      rw [h₇]
      simp [h₅]
      <;> norm_num
    exact h₆
  -- Contradiction
  have h₅ : ((2 ^ k - 1 : ℕ) * (∏ p ∈ s, ∑ i ∈ Finset.range (e p + 1), p ^ i)) % 2 =
      ((2 ^ k + 2 : ℕ) * ∏ p ∈ s, (p ^ e p + 1)) % 2 := by
    omega
  omega

theorem OMA.solution : OMA.R_OeisA63880_mod_216_of_a_R1_H2_R2.H2 := by
  intro s e k hk hs heven hodd
  exact H2_core s e k hk hs heven hodd
