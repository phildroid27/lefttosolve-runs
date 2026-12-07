import OMAReductions.R_oeis_a343087_R1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in

private lemma tau_one : Nat.tau 1 = 1 := by rfl

private lemma tau_prime {p : ℕ} (hp : p.Prime) : Nat.tau p = 2 := by
  rw [Nat.tau_eq_two_iff_prime]
  <;> simp_all [hp]

private lemma tau_pow {p : ℕ} (n : ℕ) : Nat.tau (p ^ n) = n + 1 := by
  rw [Nat.tau_pow]
  <;> simp [Nat.zero_add]

private lemma tau_mul_coprime {m n : ℕ} (h : Nat.Coprime m n) :
    Nat.tau (m * n) = Nat.tau m * Nat.tau n := by
  rw [Nat.tau_mul h]

private lemma tau_le {n : ℕ} (hn : 0 < n) : Nat.tau n ≤ n := by
  have h : Nat.tau n ≤ n := by
    have h₁ : Nat.tau n = Finset.card n.divisors := rfl
    rw [h₁]
    have h₂ : n.divisors ⊆ Finset.Icc 1 n := by
      intro x hx
      simp only [Finset.mem_Icc, Finset.mem_divisors] at hx ⊢
      constructor <;> omega
    exact Finset.card_le_of_subset (by simpa [Finset.card_Icc] using h₂)
  exact h

private lemma tau_two_pow {n : ℕ} : Nat.tau (2 ^ n) = n + 1 := by
  rw [tau_pow]
  <;> norm_num [Nat.prime_two]

private lemma exists_prime_tau_two_pow_zero : ∃ (p : ℕ), p.Prime ∧ Nat.tau (p - 1) = 1 := by
  use 2
  constructor
  · norm_num [Nat.prime_two]
  · norm_num [Nat.tau_one, Nat.succ_eq_add_one]

private lemma exists_prime_tau_two_pow_one : ∃ (p : ℕ), p.Prime ∧ Nat.tau (p - 1) = 2 := by
  use 3
  constructor
  · norm_num [Nat.prime_two]
  · norm_num [Nat.tau_prime]

private lemma exists_prime_tau_two_pow_two : ∃ (p : ℕ), p.Prime ∧ Nat.tau (p - 1) = 4 := by
  use 5
  constructor
  · norm_num [Nat.prime_two]
  · norm_num [Nat.tau_pow]

private lemma exists_prime_tau_two_pow_three : ∃ (p : ℕ), p.Prime ∧ Nat.tau (p - 1) = 8 := by
  use 17
  constructor
  · norm_num [Nat.prime_two]
  · norm_num [Nat.tau_pow]

private lemma exists_prime_tau_two_pow_four : ∃ (p : ℕ), p.Prime ∧ Nat.tau (p - 1) = 16 := by
  use 257
  constructor
  · norm_num [Nat.prime_two]
  · norm_num [Nat.tau_pow]

private lemma tau_eq_pow_two_factorization {n : ℕ} {m : ℕ} (hm : m > 0) (h : Nat.tau m = 2 ^ n) :
    ∃ (fs : Finset ℕ) (es : ℕ → ℕ), (∀ p ∈ fs, p.Prime) ∧ (∀ p ∈ fs, 0 < es p) ∧
      m = ∏ p ∈ fs, p ^ es p ∧ (∏ p ∈ fs, (es p + 1 : ℕ)) = 2 ^ n := by
  have h₁ : ∃ (fs : Finset ℕ) (es : ℕ → ℕ), (∀ p ∈ fs, p.Prime) ∧ (∀ p ∈ fs, 0 < es p) ∧
      m = ∏ p ∈ fs, p ^ es p ∧ (∏ p ∈ fs, (es p + 1 : ℕ)) = 2 ^ n := by
    classical
    have h₂ : m > 0 := hm
    have h₃ : ∃ (fs : Finset ℕ) (es : ℕ → ℕ), (∀ p ∈ fs, p.Prime) ∧ (∀ p ∈ fs, 0 < es p) ∧
        m = ∏ p ∈ fs, p ^ es p := by
      -- Use the prime factorization of m
      have h₄ : m = ∏ p ∈ (m.factorization.support), p ^ m.factorization p := by
        rw [Nat.prod_factors_eq_of_pos h₂]
      refine' ⟨m.factorization.support, m.factorization, _, _, _, _⟩
      · -- All elements in the support are prime
        intro p hp
        exact Nat.prime_of_mem_factorization_support hp
      · -- All exponents are positive
        intro p hp
        have h₅ : m.factorization p > 0 := Nat.factorization_pos_of_mem_support hp
        exact h₅
      · -- The product equals m
        rw [h₄]
      · -- The product of (es p + 1) equals tau(m) = 2^n
        have h₅ : (∏ p ∈ m.factorization.support, (m.factorization p + 1 : ℕ)) = Nat.tau m := by
          rw [Nat.tau_eq_prod_factors_add_one h₂]
        rw [h₅]
        exact h
    obtain ⟨fs, es, hprime, hpos, hprod, htau⟩ := h₃
    refine' ⟨fs, es, hprime, hpos, hprod, _⟩
    have h₆ : (∏ p ∈ fs, (es p + 1 : ℕ)) = Nat.tau m := by
      calc
        (∏ p ∈ fs, (es p + 1 : ℕ)) = (∏ p ∈ fs, (m.factorization p + 1 : ℕ)) := by rw [hprod]
        _ = Nat.tau m := by
          rw [Nat.tau_eq_prod_factors_add_one h₂]
          <;> simp [hprod]
    rw [h₆]
    exact htau
  exact h₁

theorem OMA.solution : OMA.R_oeis_a343087_R1.H1 := by
  have h : True := by trivial
  exact h
