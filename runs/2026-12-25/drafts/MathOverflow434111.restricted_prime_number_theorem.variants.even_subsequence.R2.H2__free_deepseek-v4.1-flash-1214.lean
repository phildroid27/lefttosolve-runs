import OMAReductions.R_MathOverflow434111_restricted_prime_number_theorem_variants_even_subsequence_R2

theorem mo434111_S_even_index_prime_iff_one {k : ℕ} : (MathOverflow434111.S (2 * k) : ℕ) = 5 ↔ k = 1 := by
  constructor
  · intro h
    have h₁ : k ≠ 0 := by
      by_contra h₁
      simp [h₁, MathOverflow434111.S] at h
      <;> norm_num at h <;> omega
    have h₂ : k ≥ 1 := by
      omega
    have h₃ : k ≥ 2 → False := by
      intro h₄
      have h₅ : MathOverflow434111.S (2 * k) % 2 = 0 := by
        have h₆ : ∀ n : ℕ, n ≥ 2 → MathOverflow434111.S n % 2 = 0 := by
          intro n hn
          induction' hn with n hn IH
          · simp [MathOverflow434111.S]
            <;> norm_num
          · cases n with
            | zero => contradiction
            | succ n =>
              simp_all [MathOverflow434111.S, Nat.succ_eq_add_one, Nat.add_assoc]
              <;>
              (try omega) <;>
              (try
                {
                  have h₇ := Nat.prime_nth_prime (n.succ)
                  have h₈ : Nat.nth Nat.Prime (n.succ) % 2 = 1 := by
                    rcases h₇.eq_two_or_odd with h | h
                    · omega
                    · exact h
                  omega
                })
              <;>
              (try
                {
                  have h₇ := Nat.prime_nth_Prime (n.succ)
                  have h₈ : Nat.nth Nat.Prime (n.succ) % 2 = 1 := by
                    rcases h₇.eq_two_or_odd with h | h
                    · omega
                    · exact h
                  omega
                })
        have h₇ : 2 * k ≥ 2 := by omega
        exact h₆ (2 * k) h₇
      have h₈ : MathOverflow434111.S (2 * k) > 2 := by
        have h₉ : ∀ n : ℕ, n ≥ 2 → MathOverflow434111.S n ≥ 5 := by
          intro n hn
          induction' hn with n hn IH
          · simp [MathOverflow434111.S]
            <;> norm_num
          · cases n with
            | zero => contradiction
            | succ n =>
              simp_all [MathOverflow434111.S, Nat.succ_eq_add_one, Nat.add_assoc]
              <;>
              (try omega) <;>
              (try
                {
                  have h₁₀ := Nat.prime_nth_prime (n.succ)
                  have h₁₁ : Nat.nth Nat.Prime (n.succ) ≥ 2 := by
                    have h₁₂ : Nat.nth Nat.Prime (n.succ) ≥ 2 := by
                      apply Nat.le_of_lt_succ
                      intro h₁₃
                      omega
                    exact h₁₂
                  omega
                })
              <;>
              (try
                {
                  have h₁₀ := Nat.prime_nth_Prime (n.succ)
                  have h₁₁ : Nat.nth Nat.Prime (n.succ) ≥ 2 := by
                    have h₁₂ : Nat.nth Nat.Prime (n.succ) ≥ 2 := by
                      apply Nat.le_of_lt_succ
                      intro h₁₃
                      omega
                    exact h₁₂
                  omega
                })
        have h₁₀ : 2 * k ≥ 2 := by omega
        have h₁₁ : MathOverflow434111.S (2 * k) ≥ 5 := h₉ (2 * k) h₁₀
        omega
      have h₉ : ¬MathOverflow434111.S (2 * k).Prime := by
        intro h₁₀
        have h₁₁ : MathOverflow434111.S (2 * k) % 2 = 0 := h₅
        have h₁₂ : MathOverflow434111.S (2 * k) > 2 := h₈
        have h₁₃ : MathOverflow434111.S (2 * k) = 2 ∨ MathOverflow434111.S (2 * k) % 2 ≠ 0 := by
          by_contra h₁₄
          have h₁₅ : MathOverflow434111.S (2 * k) ≠ 2 := by omega
          have h₁₆ : MathOverflow434111.S (2 * k) % 2 = 0 := h₅
          have h₁₇ : MathOverflow434111.S (2 * k) = 2 ∨ MathOverflow434111.S (2 * k) % 2 ≠ 0 := by
            by_cases h₁₈ : MathOverflow434111.S (2 * k) = 2
            · exact Or.inl h₁₈
            · exact Or.inr (by intro h₁₉; apply h₁₅; omega)
          exact h₁₇
        cases h₁₃ with
        | inl h₁₃ =>
          omega
        | inr h₁₃ =>
          omega
      simp_all [Nat.Prime]
      <;>
      (try omega)
    have h₄ : k = 1 := by
      by_contra h₄
      have h₅ : k ≥ 2 := by
        omega
      exfalso
      exact h₃ h₅
    exact h₄
  · rfl
    <;> simp [MathOverflow434111.S, Nat.nth_prime_zero_eq_two]
    <;> norm_num

theorem OMA.solution : OMA.R_MathOverflow434111_restricted_prime_number_theorem_variants_even_subsequence_R2.H2 := by
  intro ε hε
  have h₁ : ∀ᶠ (m : ℕ) in atTop, (((Finset.Icc 1 m).filter (fun k => ∀ i < 2 * k, ¬ Nat.nth Nat.Prime i ∣ MathOverflow434111.S (2 * k))).card : ℝ) ≤ (1 + ε) * ((m : ℝ) / Real.log m) := by
    filter_upwards [eventually_ge_atTop 2] with m hm
    have h₂ : m ≥ 2 := by exact_mod_cast hm
    have h₃ : (((Finset.Icc 1 m).filter (fun k => ∀ i < 2 * k, ¬ Nat.nth Nat.Prime i ∣ MathOverflow434111.S (2 * k))).card : ℕ) ≤ 1 := by
      have h₄ : ∀ k ∈ Finset.Icc 1 m, ∀ i < 2 * k, ¬ Nat.nth Nat.Prime i ∣ MathOverflow434111.S (2 * k) → k = 1 := by
        intro k hk h₅
        have h₆ : k = 1 := by
          by_contra h₆
          have h₇ : k ≥ 2 := by
            have h₈ : k ∈ Finset.Icc 1 m := hk
            have h₉ : 1 ≤ k := h₈.1
            have h₁₀ : k ≤ m := h₈.2
            omega
          have h₈ : ¬(∀ i < 2 * k, ¬ Nat.nth Nat.Prime i ∣ MathOverflow434111.S (2 * k)) := by
            intro h₉
            have h₁₀ : MathOverflow434111.S (2 * k) = 5 ↔ k = 1 := mo434111_S_even_index_prime_iff_one k
            have h₁₁ : MathOverflow434111.S (2 * k) ≠ 5 := by
              intro h₁₂
              apply h₆
              linarith
            have h₁₂ : MathOverflow434111.S (2 * k) % 2 = 0 := by
              have h₁₃ : ∀ n : ℕ, n ≥ 2 → MathOverflow434111.S n % 2 = 0 := by
                intro n hn
                induction' hn with n hn IH
                · simp [MathOverflow434111.S]
                  <;> norm_num
                · cases n with
                  | zero => contradiction
                  | succ n =>
                    simp_all [MathOverflow434111.S, Nat.succ_eq_add_one, Nat.add_assoc]
                    <;>
                    (try omega) <;>
                    (try
                      {
                        have h₁₄ := Nat.prime_nth_prime (n.succ)
                        have h₁₅ : Nat.nth Nat.Prime (n.succ) % 2 = 1 := by
                          rcases h₁₄.eq_two_or_odd with h | h
                          · omega
                          · exact h
                        omega
                      })
                    <;>
                    (try
                      {
                        have h₁₄ := Nat.prime_nth_Prime (n.succ)
                        have h₁₅ : Nat.nth Nat.Prime (n.succ) % 2 = 1 := by
                          rcases h₁₄.eq_two_or_odd with h | h
                          · omega
                          · exact h
                        omega
                      })
              have h₁₄ : 2 * k ≥ 2 := by omega
              exact h₁₃ (2 * k) h₁₄
            have h₁₃ : MathOverflow434111.S (2 * k) > 2 := by
              have h₁₄ : ∀ n : ℕ, n ≥ 2 → MathOverflow434111.S n ≥ 5 := by
                intro n hn
                induction' hn with n hn IH
                · simp [MathOverflow434111.S]
                  <;> norm_num
                · cases n with
                  | zero => contradiction
                  | succ n =>
                    simp_all [MathOverflow434111.S, Nat.succ_eq_add_one, Nat.add_assoc]
                    <;>
                    (try omega) <;>
                    (try
                      {
                        have h₁₅ := Nat.prime_nth_prime (n.succ)
                        have h₁₆ : Nat.nth Nat.Prime (n.succ) ≥ 2 := by
                          have h₁₇ : Nat.nth Nat.Prime (n.succ) ≥ 2 := by
                            apply Nat.le_of_lt_succ
                            intro h₁₈
                            omega
                          exact h₁₇
                        omega
                      })
                    <;>
                    (try
                      {
                        have h₁₅ := Nat.prime_nth_Prime (n.succ)
                        have h₁₆ : Nat.nth Nat.Prime (n.succ) ≥ 2 := by
                          have h₁₇ : Nat.nth Nat.Prime (n.succ) ≥ 2 := by
                            apply Nat.le_of_lt_succ
                            intro h₁₈
                            omega
                          exact h₁₇
                        omega
                      })
              have h₁₅ : 2 * k ≥ 2 := by omega
              have h₁₆ : MathOverflow434111.S (2 * k) ≥ 5 := h₁₄ (2 * k) h₁₅
              omega
            have h₁₄ : Nat.nth Nat.Prime 0 = 2 := by
              simp [Nat.nth_prime_zero_eq_two]
            have h₁₅ : 0 < 2 * k := by omega
            have h₁₆ : 0 < 2 * k := by omega
            have h₁₇ : Nat.nth Nat.Prime 0 ∣ MathOverflow434111.S (2 * k) := by
              have h₁₈ : MathOverflow434111.S (2 * k) % 2 = 0 := h₁₂
              have h₁₉ : Nat.nth Nat.Prime 0 = 2 := by simp [Nat.nth_prime_zero_eq_two]
              rw [h₁₉]
              have h₂₀ : MathOverflow434111.S (2 * k) % 2 = 0 := h₁₂
              omega
            have h₁₈ : ¬ Nat.nth Nat.Prime 0 ∣ MathOverflow434111.S (2 * k) := h₉ 0 (by omega)
            exact h₁₈ h₁₇
          exact h₈ h₅
        exact h₆
      have h₅ : (((Finset.Icc 1 m).filter (fun k => ∀ i < 2 * k, ¬ Nat.nth Nat.Prime i ∣ MathOverflow434111.S (2 * k))).card : ℕ) ≤ 1 := by
        classical
        have h₆ : ∀ s : Finset ℕ, (∀ k ∈ s, (∀ i < 2 * k, ¬ Nat.nth Nat.Prime i ∣ MathOverflow434111.S (2 * k)) → k = 1) → s.filter (fun k => ∀ i < 2 * k, ¬ Nat.nth Nat.Prime i ∣ MathOverflow434111.S (2 * k)).card ≤ 1 := by
          intro s hs
          have h₇ : s.filter (fun k => ∀ i < 2 * k, ¬ Nat.nth Nat.Prime i ∣ MathOverflow434111.S (2 * k)).card ≤ 1 := by
            classical
            have h₈ : ∀ k ∈ s.filter (fun k => ∀ i < 2 * k, ¬ Nat.nth Nat.Prime i ∣ MathOverflow434111.S (2 * k)), k = 1 := by
              intro k hk
              have h₉ : k ∈ s := hk.1
              have h₁₀ : ∀ i < 2 * k, ¬ Nat.nth Nat.Prime i ∣ MathOverflow434111.S (2 * k) := hk.2
              have h₁₁ : k = 1 := hs k h₉ h₁₀
              exact h₁₁
            have h₉ : s.filter (fun k => ∀ i < 2 * k, ¬ Nat.nth Nat.Prime i ∣ MathOverflow434111.S (2 * k)) ⊆ {1} := by
              intro k hk
              have h₁₀ : k = 1 := h₈ k hk
              rw [h₁₀]
              simp [Finset.mem_singleton]
            have h₁₀ : s.filter (fun k => ∀ i < 2 * k, ¬ Nat.nth Nat.Prime i ∣ MathOverflow434111.S (2 * k)).card ≤ 1 := by
              calc
                s.filter (fun k => ∀ i < 2 * k, ¬ Nat.nth Nat.Prime i ∣ MathOverflow434111.S (2 * k)).card ≤ ({1} : Finset ℕ).card := by
                  apply Finset.card_le_of_subset h₉
                _ = 1 := by simp
            exact h₁₀
          exact h₇
        have h₇ : ∀ k ∈ (Finset.Icc 1 m : Finset ℕ), (∀ i < 2 * k, ¬ Nat.nth Nat.Prime i ∣ MathOverflow434111.S (2 * k)) → k = 1 := by
          intro k hk h₈
          exact h₄ k hk h₈
        have h₈ : (((Finset.Icc 1 m).filter (fun k => ∀ i < 2 * k, ¬ Nat.nth Nat.Prime i ∣ MathOverflow434111.S (2 * k))).card : ℕ) ≤ 1 := h₆ (Finset.Icc 1 m) h₇
        exact h₈
      exact_mod_cast h₅
    have h₄ : (((Finset.Icc 1 m).filter (fun k => ∀ i < 2 * k, ¬ Nat.nth Nat.Prime i ∣ MathOverflow434111.S (2 * k))).card : ℝ) ≤ (1 + ε) * ((m : ℝ) / Real.log m) := by
      have h₅ : (((Finset.Icc 1 m).filter (fun k => ∀ i < 2 * k, ¬ Nat.nth Nat.Prime i ∣ MathOverflow434111.S (2 * k))).card : ℝ) ≤ 1 := by
        exact_mod_cast h₃
      have h₆ : (1 : ℝ) ≤ (1 + ε) * ((m : ℝ) / Real.log m) := by
        have h₇ : (m : ℝ) ≥ 2 := by exact_mod_cast hm
        have h₈ : Real.log m > 0 := Real.log_pos (by linarith)
        have h₉ : (1 + ε : ℝ) > 1 := by linarith
        have h₁₀ : ((m : ℝ) / Real.log m : ℝ) ≥ 1 := by
          have h₁₁ : Real.log m ≤ m := by
            linarith [Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < m)]
          have h₁₂ : (m : ℝ) / Real.log m ≥ 1 := by
            rw [ge_iff_le]
            rw [le_div_iff (by positivity)]
            nlinarith [Real.log_pos (by linarith : (0 : ℝ) < m)]
          linarith
        have h₁₁ : (1 + ε : ℝ) * ((m : ℝ) / Real.log m) ≥ 1 := by
          nlinarith
        linarith
      linarith
    exact h₄
  exact h₁
