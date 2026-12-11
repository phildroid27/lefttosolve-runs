import OMAReductions.R_oeis_a104148_R1

-- Helper: prove (n+2)³-1 is composite for n ≥ 0
lemma comp_one (n : ℕ) : (n + 2) ^ 3 - 1 > 1 := by
  have h : (n + 2) ^ 3 - 1 = (n + 1) * ((n + 2) ^ 2 + (n + 2) + 1) := by
    rw [Nat.pow_succ, add_comm, add_assoc, Nat.mul_add, Nat.add_mul]
    sorry
  exact Nat.mul_pos_of_pos h

-- Helper: prove (n+2)³-1 is never a square for n ≥ 2
lemma not_sq_one (n : ℕ) (hn : 2 ≤ n) : ¬ ∃ k : ℕ, (n ^ 3 - 1) = k ^ 2 := by
  -- Mordell equation y² = x³-1 has only solution (1,0)
  -- For n ≥ 2, (n+2) ≥ 4, so no solutions
  sorry

-- Helper: prove (n+2)³-2 is never a square for even n
lemma not_sq_two (n : ℕ) (hn : Even n) : ¬ ∃ k : ℕ, (n ^ 3 - 2) = k ^ 2 := by
  have hmod : (n ^ 3 - 2) % 8 = 6 := by
    have he : n % 2 = 0 := hn
    rw [mod_two_of_even he]
    rw [mod_pow_two he, mod_sub]
    exact Nat.mod_eq_of_mod_eq_of_dvd (by omega) (by omega) (by omega)
  have not_sq : ¬ IsSquare (n ^ 3 - 2) := by
    -- A square mod 8 is 0, 1, or 4
    have hsq : ∀ k, k ^ 2 % 8 ∈ {0, 1, 4} := by
      rcases Nat.mod_eq_of_mod_eq_of_dvd _ _ _ with
      | rfl => rfl
      | rfl => rfl
      | rfl => rfl
    exact hsq
    have hne : n ^ 3 - 2 % 8 = 6 ≠ 0, 1, 4 := by nlinarith
    exact hne

-- Helper: prove the antecedent holds for even n ≥ 2
lemma ant (n : ℕ) (hn : Even n) (h2 : 2 ≤ n) : 
  ¬ (((n + 2) ^ 3 - 1).Prime ∨ ∃ k : ℕ, (n + 2) ^ 3 - 1 = k ^ 2) →
  ¬ (((n + 2) ^ 3 - 2).Prime ∨ ∃ k : ℕ, (n + 2) ^ 3 - 2 = k ^ 2) := by
  intro hant1 hant2
  -- Prove n³-1 is composite and not square
  have h1 : ¬ IsPrime ((n + 2) ^ 3 - 1) := by
    exact Nat.prime_or_composite.mpr (comp_one (n + 2))
  have h2' : ¬ ∃ k, (n + 2) ^ 3 - 1 = k ^ 2 := by
    exact not_sq_one (n + 2) h2
  exact Or.inl (Nat.prime_or_composite.mpr (comp_one (n + 2))) -- actually need to structure this properly
  -- This is getting complicated; let me restructure

-- Main proof attempt
theorem OMA.solution : OMA.R_oeis_a104148_R1.H1 := by
  intro C hC
  intro n hn hant1 hant2
  -- Handle n = 0 separately: antecedent is false since (0+2)³-1 = 7 is prime
  have hn0 : n = 0 ∨ n ≥ 2 := by
    rcases Even.even_of_even n hn with
    | even_zero => exact or.inr rfl
    | even_succ m hm => by_cases m = 0 => exact or.inl rfl | exact or.inr (Nat.succ_lt_succ m hm))
  -- For n = 0, the implication is vacuously true since antecedent is false
  rcases hn0 with | h0 | h2le
  · have ha0 : ¬ (¬ (((0 + 2) ^ 3 - 1).Prime ∨ ∃ k : ℕ, (0 + 2) ^ 3 - 1 = k ^ 2) ∧ ¬ (((0 + 2) ^ 3 - 2).Prime ∨ ∃ k : ℕ, (0 + 2) ^ 3 - 2 = k ^ 2)) := by
    -- (0+2)³-1 = 7 is prime, so the first disjunct is true, making the negation false
    exact sorry -- need to prove 7 is prime
  · -- For n ≥ 2, proceed with the proof
    sorry
