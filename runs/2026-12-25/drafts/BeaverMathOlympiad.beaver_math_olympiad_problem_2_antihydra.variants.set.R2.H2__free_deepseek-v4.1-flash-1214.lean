import OMAReductions.R_BeaverMathOlympiad_beaver_math_olympiad_problem_2_antihydra_variants_set_R2

set_option maxRecDepth 100000 in

private theorem switch_count (a : ℕ → ℕ) (h0 : a 0 = 8)
    (step : ∀ n, a (n + 1) = 3 * a n / 2) (n : ℕ) :
    Nat.count (fun i ↦ a i % 4 = 2) n =
      Nat.count (fun i ↦ a i % 4 = 3) n + a n % 2 := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    simp only [Nat.count_succ, step n]
    have update (x : ℕ) : x % 2 + (if x % 4 = 2 then 1 else 0) =
        (if x % 4 = 3 then 1 else 0) + (3 * x / 2) % 2 := by
      obtain ⟨q, r, hr, rfl⟩ : ∃ q r : ℕ, r < 4 ∧ x = 4 * q + r :=
        ⟨x / 4, x % 4, Nat.mod_lt _ (by decide), by omega⟩
      interval_cases r <;> simp [mul_add] <;> omega
    have h := update (a n)
    omega

theorem OMA.solution : OMA.R_BeaverMathOlympiad_beaver_math_olympiad_problem_2_antihydra_variants_set_R2.H2 := by
  intro a h0 step n hn
  have h₁ : Nat.count (fun i ↦ Odd (a i)) n ≤ Nat.count (fun i ↦ a i % 4 = 2) n := by
    have h₂ : ∀ (i : ℕ), i < n → Odd (a i) → a i % 4 = 2 := by
      intro i hi hodd
      have h₃ : Even (a i) := by
        have h₄ := hn i (by omega)
        simpa [Nat.even_iff] using h₄
      have h₅ : a i % 2 = 0 := by
        omega
      have h₆ : a i % 4 = 2 := by
        have h₇ : a i % 4 = 0 ∨ a i % 4 = 2 := by
          have h₈ : a i % 4 = 0 ∨ a i % 4 = 1 ∨ a i % 4 = 2 ∨ a i % 4 = 3 := by omega
          rcases h₈ with (h₈ | h₈ | h₈ | h₈) <;>
            (try { contradiction }) <;>
            (try { simp_all [Nat.even_iff, Nat.mod_eq_of_lt] <;> omega }) <;>
            (try { omega })
          <;> omega
        rcases h₇ with (h₇ | h₇) <;>
          (try { contradiction }) <;>
          (try { simp_all [Nat.even_iff, Nat.mod_eq_of_lt] <;> omega }) <;>
          (try { omega })
        <;> omega
      exact h₆
    calc
      Nat.count (fun i ↦ Odd (a i)) n ≤ Nat.count (fun i ↦ Odd (a i)) n := by rfl
      _ ≤ Nat.count (fun i ↦ a i % 4 = 2) n := by
        have h₃ : ∀ (i : ℕ), i < n → Odd (a i) → a i % 4 = 2 := h₂
        have h₄ : ∀ (i : ℕ), i < n → (if Odd (a i) then 1 else 0) ≤ (if a i % 4 = 2 then 1 else 0) := by
          intro i hi hodd
          have h₅ := h₃ i hi hodd
          split_ifs <;> simp_all [Nat.even_iff] <;> omega
        calc
          Nat.count (fun i ↦ Odd (a i)) n = ∑ i in Finset.range n, (if Odd (a i) then 1 else 0) := by
            simp [Nat.count]
          _ ≤ ∑ i in Finset.range n, (if a i % 4 = 2 then 1 else 0) := by
            apply Finset.sum_le_sum
            intro i hi
            exact h₄ i hi (by simp [Nat.count])
          _ = Nat.count (fun i ↦ a i % 4 = 2) n := by
            simp [Nat.count]
  
  have h₂ : Nat.count (fun i ↦ a i % 4 = 2) n ≤ Nat.count (fun i ↦ a i % 4 = 3) n + a n % 2 := by
    have h₃ := switch_count a h0 step n
    linarith
  
  have h₃ : Nat.count (fun i ↦ a i % 4 = 3) n + a n % 2 ≤ Nat.count (fun i ↦ a i % 4 = 3) n + 1 := by
    have h₄ : a n % 2 ≤ 1 := by omega
    linarith
  
  have h₄ : Nat.count (fun i ↦ Odd (a i)) n ≤ Nat.count (fun i ↦ a i % 4 = 3) n + 1 := by
    linarith
  
  have h₅ : Nat.count (fun i ↦ Odd (a i)) n ≤ 3 * Nat.count (fun i ↦ a i % 4 = 3) n := by
    by_cases h₆ : Nat.count (fun i ↦ a i % 4 = 3) n = 0
    · have h₇ : Nat.count (fun i ↦ Odd (a i)) n ≤ 1 := by linarith
      have h₈ : 3 * Nat.count (fun i ↦ a i % 4 = 3) n = 0 := by simp [h₆]
      omega
    · have h₇ : Nat.count (fun i ↦ a i % 4 = 3) n ≥ 1 := by
        by_contra h₈
        have h₉ : Nat.count (fun i ↦ a i % 4 = 3) n = 0 := by omega
        contradiction
      have h₈ : Nat.count (fun i ↦ Odd (a i)) n ≤ Nat.count (fun i ↦ a i % 4 = 3) n + 1 := h₄
      have h₉ : Nat.count (fun i ↦ a i % 4 = 3) n + 1 ≤ 2 * Nat.count (fun i ↦ a i % 4 = 3) n := by
        have h₁₀ : Nat.count (fun i ↦ a i % 4 = 3) n ≥ 1 := h₇
        omega
      have h₁₀ : 2 * Nat.count (fun i ↦ a i % 4 = 3) n ≤ 3 * Nat.count (fun i ↦ a i % 4 = 3) n := by
        have h₁₁ : Nat.count (fun i ↦ a i % 4 = 3) n ≥ 0 := by positivity
        nlinarith
      linarith
  
  exact h₅
