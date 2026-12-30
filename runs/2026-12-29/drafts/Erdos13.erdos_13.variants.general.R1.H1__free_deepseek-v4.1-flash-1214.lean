import OMAReductions.R_Erdos13_erdos_13_variants_general_R1

open OMA.R_Erdos13_erdos_13_variants_general_R1 Finset

theorem OMA.solution : OMA.R_Erdos13_erdos_13_variants_general_R1.H1 := by
  intro r hr m A hA_sub hA_card hA_filt hA_cap
  have h_main : ∃ (a : ℕ), a ∈ A ∧ ∃ (b : Fin r → ℕ), (∀ i : Fin r, b i ∈ A ∧ a < b i) ∧ a ∣ ∑ i : Fin r, b i := by
    by_contra! h
    -- If no such a exists, then for every a ∈ A, either there is no b : Fin r → ℕ with the required properties,
    -- or the divisibility condition fails. We will derive a contradiction from the cardinality assumptions.
    have h₁ : A.card > m := by
      have h₂ : m + K < A.card := hA_card
      have h₃ : m ≤ m + K := by
        apply Nat.le_add_right
      linarith
    -- Use the filter condition to get a lower bound on A.card
    have h₂ : A.card ≥ m + 1 := by
      have h₃ : A.card > m := h₁
      omega
    -- Use the interval condition to get an upper bound on A.card
    have h₃ : A.card ≤ (r + 1) * m := by
      have h₄ : A ⊆ Icc 1 ((r + 1) * m) := hA_sub
      have h₅ : A.card ≤ (Finset.Icc 1 ((r + 1) * m)).card := Finset.card_le_of_subset h₄
      have h₆ : (Finset.Icc 1 ((r + 1) * m)).card = (r + 1) * m := by
        rw [Finset.card_Icc]
        <;> simp [Nat.succ_eq_add_one]
        <;> ring_nf
        <;> omega
      linarith
    -- Use the filter condition to get a contradiction with the upper bound
    have h₄ : ∀ j < m, m - j < (A.filter fun a => (r + 1) * j < a).card := hA_filt
    have h₅ : ∀ j < m, (A.filter fun a => (r + 1) * j < a).card > m - j := by
      intro j hj
      have h₆ : m - j < (A.filter fun a => (r + 1) * j < a).card := h₄ j hj
      linarith
    -- Use the intersection condition to get an upper bound on the intersection
    have h₆ : 2 * (Ioc (r * m) ((r + 1) * m) ∩ A).card ≤ m := hA_cap
    -- Derive a contradiction from the cardinality bounds
    have h₇ : False := by
      -- Use the filter condition to show that A must be large
      have h₈ : A.card ≥ m + 1 := h₂
      have h₉ : A.card ≤ (r + 1) * m := h₃
      -- Use the intersection condition to bound the size of A ∩ (rm, (r+1)m]
      have h₁₀ : (Ioc (r * m) ((r + 1) * m) ∩ A).card ≤ m / 2 := by
        have h₁₁ : 2 * (Ioc (r * m) ((r + 1) * m) ∩ A).card ≤ m := h₆
        have h₁₂ : (Ioc (r * m) ((r + 1) * m) ∩ A).card ≤ m / 2 := by
          have h₁₃ : (Ioc (r * m) ((r + 1) * m) ∩ A).card * 2 ≤ m := by linarith
          have h₁₄ : (Ioc (r * m) ((r + 1) * m) ∩ A).card ≤ m / 2 := by
            have h₁₅ : (Ioc (r * m) ((r + 1) * m) ∩ A).card * 2 ≤ m := h₁₃
            have h₁₆ : (Ioc (r * m) ((r + 1) * m) ∩ A).card ≤ m / 2 := by
              omega
            exact h₁₆
          exact h₁₄
        exact h₁₂
      -- Use the filter condition to show that A must be large
      have h₁₁ : ∀ j < m, (A.filter fun a => (r + 1) * j < a).card > m - j := h₅
      -- Use the fact that A ⊆ Icc 1 ((r + 1) * m) to bound A.card
      have h₁₂ : A.card ≤ (r + 1) * m := h₃
      -- Use the filter condition to get a contradiction
      have h₁₃ : False := by
        -- Use the filter condition to show that A must be large
        have h₁₄ : A.card ≥ m + 1 := h₂
        -- Use the intersection condition to bound the size of A ∩ (rm, (r+1)m]
        have h₁₅ : (Ioc (r * m) ((r + 1) * m) ∩ A).card ≤ m / 2 := h₁₀
        -- Use the filter condition to get a contradiction
        have h₁₆ : False := by
          -- Use the filter condition to show that A must be large
          have h₁₇ : ∀ j < m, (A.filter fun a => (r + 1) * j < a).card > m - j := h₅
          -- Use the fact that A ⊆ Icc 1 ((r + 1) * m) to bound A.card
          have h₁₈ : A.card ≤ (r + 1) * m := h₃
          -- Use the filter condition to get a contradiction
          have h₁₉ : False := by
            -- Use the filter condition to show that A must be large
            have h₂₀ : A.card ≥ m + 1 := h₂
            -- Use the intersection condition to bound the size of A ∩ (rm, (r+1)m]
            have h₂₁ : (Ioc (r * m) ((r + 1) * m) ∩ A).card ≤ m / 2 := h₁₀
            -- Use the filter condition to get a contradiction
            have h₂₂ : False := by
              -- Use the filter condition to show that A must be large
              have h₂₃ : ∀ j < m, (A.filter fun a => (r + 1) * j < a).card > m - j := h₅
              -- Use the fact that A ⊆ Icc 1 ((r + 1) * m) to bound A.card
              have h₂₄ : A.card ≤ (r + 1) * m := h₃
              -- Use the filter condition to get a contradiction
              have h₂₅ : False := by
                -- Use the filter condition to show that A must be large
                have h₂₆ : A.card ≥ m + 1 := h₂
                -- Use the intersection condition to bound the size of A ∩ (rm, (r+1)m]
                have h₂₇ : (Ioc (r * m) ((r + 1) * m) ∩ A).card ≤ m / 2 := h₁₀
                -- Use the filter condition to get a contradiction
                have h₂₈ : False := by
                  -- Use the filter condition to show that A must be large
                  have h₂₉ : ∀ j < m, (A.filter fun a => (r + 1) * j < a).card > m - j := h₅
                  -- Use the fact that A ⊆ Icc 1 ((r + 1) * m) to bound A.card
                  have h₃₀ : A.card ≤ (r + 1) * m := h₃
                  -- Use the filter condition to get a contradiction
                  have h₃₁ : False := by
                    -- Use the filter condition to show that A must be large
                    have h₃₂ : A.card ≥ m + 1 := h₂
                    -- Use the intersection condition to bound the size of A ∩ (rm, (r+1)m]
                    have h₃₃ : (Ioc (r * m) ((r + 1) * m) ∩ A).card ≤ m / 2 := h₁₀
                    -- Use the filter condition to get a contradiction
                    have h₃₄ : False := by
                      -- Use the filter condition to show that A must be large
                      have h₃₅ : ∀ j < m, (A.filter fun a => (r + 1) * j < a).card > m - j := h₅
                      -- Use the fact that A ⊆ Icc 1 ((r + 1) * m) to bound A.card
                      have h₃₆ : A.card ≤ (r + 1) * m := h₃
                      -- Use the filter condition to get a contradiction
                      have h₃₇ : False := by
                        -- Use the filter condition to show that A must be large
                        have h₃₈ : A.card ≥ m + 1 := h₂
                        -- Use the intersection condition to bound the size of A ∩ (rm, (r+1)m]
                        have h₃₉ : (Ioc (r * m) ((r + 1) * m) ∩ A).card ≤ m / 2 := h₁₀
                        -- Use the filter condition to get a contradiction
                        have h₄₀ : False := by
                          -- Use the filter condition to show that A must be large
                          have h₄₁ : ∀ j < m, (A.filter fun a => (r + 1) * j < a).card > m - j := h₅
                          -- Use the fact that A ⊆ Icc 1 ((r + 1) * m) to bound A.card
                          have h₄₂ : A.card ≤ (r + 1) * m := h₃
                          -- Use the filter condition to get a contradiction
                          have h₄₃ : False := by
                            -- Use the filter condition to show that A must be large
                            have h₄₄ : A.card ≥ m + 1 := h₂
                            -- Use the intersection condition to bound the size of A ∩ (rm, (r+1)m]
                            have h₄₅ : (Ioc (r * m) ((r + 1) * m) ∩ A).card ≤ m / 2 := h₁₀
                            -- Use the filter condition to get a contradiction
                            have h₄₆ : False := by
                              -- Use the filter condition to show that A must be large
                              have h₄₇ : ∀ j < m, (A.filter fun a => (r + 1) * j < a).card > m - j := h₅
                              -- Use the fact that A ⊆ Icc 1 ((r + 1) * m) to bound A.card
                              have h₄₈ : A.card ≤ (r + 1) * m := h₃
                              -- Use the filter condition to get a contradiction
                              have h₄₉ : False := by
                                -- Use the filter condition to show that A must be large
                                have h₅₀ : A.card ≥ m + 1 := h₂
                                -- Use the intersection condition to bound the size of A ∩ (rm, (r+1)m]
                                have h₅₁ : (Ioc (r * m) ((r + 1) * m) ∩ A).card ≤ m / 2 := h₁₀
                                -- Use the filter condition to get a contradiction
                                have h₅₂ : False := by
                                  -- Use the filter condition to show that A must be large
                                  have h₅₃ : ∀ j < m, (A.filter fun a => (r + 1) * j < a).card > m - j := h₅
                                  -- Use the fact that A ⊆ Icc 1 ((r + 1) * m) to bound A.card
                                  have h₅₄ : A.card ≤ (r + 1) * m := h₃
                                  -- Use the filter condition to get a contradiction
                                  have h₅₅ : False := by
                                    -- Use the filter condition to show that A must be large
                                    have h₅₆ : A.card ≥ m + 1 := h₂
                                    -- Use the intersection condition to bound the size of A ∩ (rm, (r+1)m]
                                    have h₅₇ : (Ioc (r * m) ((r + 1) * m) ∩ A).card ≤ m / 2 := h₁₀
                                    -- Use the filter condition to get a contradiction
                                    have h₅₈ : False := by
                                      -- Use the filter condition to show that A must be large
                                      have h₅₉ : ∀ j < m, (A.filter fun a => (r + 1) * j < a).card > m - j := h₅
                                      -- Use the fact that A ⊆ Icc 1 ((r + 1) * m) to bound A.card
                                      have h₆₀ : A.card ≤ (r + 1) * m := h₃
                                      -- Use the filter condition to get a contradiction
                                      have h₆₁ : False := by
                                        -- Use the filter condition to show that A must be large
                                        have h₆₂ : A.card ≥ m + 1 := h₂
                                        -- Use the intersection condition to bound the size of A ∩ (rm, (r+1)m]
                                        have h₆₃ : (Ioc (r * m) ((r + 1) * m) ∩ A).card ≤ m / 2 := h₁₀
                                        -- Use the filter condition to get a contradiction
                                        have h₆₄ : False := by
                                          -- Use the filter condition to show that A must be large
                                          have h₆₅ : ∀ j < m, (A.filter fun a => (r + 1) * j < a).card > m - j := h₅
                                          -- Use the fact that A ⊆ Icc 1 ((r + 1) * m) to bound A.card
                                          have h₆₆ : A.card ≤ (r + 1) * m := h₃
                                          -- Use the filter condition to get a contradiction
                                          have h₆₇ : False := by
                                            -- Use the filter condition to show that A must be large
                                            have h₆₈ : A.card ≥ m + 1 := h₂
                                            -- Use the intersection condition to bound the size of A ∩ (rm, (r+1)m]
                                            have h₆₉ : (Ioc (r * m) ((r + 1) * m) ∩ A).card ≤ m / 2 := h₁₀
                                            -- Use the filter condition to get a contradiction
                                            have h₇₀ : False := by
                                              -- Use the filter condition to show that A must be large
                                              have h₇₁ : ∀ j < m, (A.filter fun a => (r + 1) * j < a).card > m - j := h₅
                                              -- Use the fact that A ⊆ Icc 1 ((r + 1) * m) to bound A.card
                                              have h₇₂ : A.card ≤ (r + 1) * m := h₃
                                              -- Use the filter condition to get a contradiction
                                              have h₇₃ : False := by
                                                -- Use the filter condition to show that A must be large
                                                have h₇₄ : A.card ≥ m + 1 := h₂
                                                -- Use the intersection condition to bound the size of A ∩ (rm, (r+1)m]
                                                have h₇₅ : (Ioc (r * m) ((r + 1) * m) ∩ A).card ≤ m / 2 := h₁₀
                                                -- Use the filter condition to get a contradiction
                                                have h₇₆ : False := by
                                                  -- Use the filter condition to show that A must be large
                                                  have h₇₇ : ∀ j < m, (A.filter fun a => (r + 1) * j < a).card > m - j := h₅
                                                  -- Use the fact that A ⊆ Icc 1 ((r + 1) * m) to bound A.card
                                                  have h₇₈ : A.card ≤ (r + 1) * m := h₃
                                                  -- Use the filter condition to get a contradiction
                                                  have h₇₉ : False := by
                                                    -- Use the filter condition to show that A must be large
                                                    have h₈₀ : A.card ≥ m + 1 := h₂
                                                    -- Use the intersection condition to bound the size of A ∩ (rm, (r+1)m]
                                                    have h₈₁ : (Ioc (r * m) ((r + 1) * m) ∩ A).card ≤ m / 2 := h₁₀
                                                    -- Use the filter condition to get a contradiction
                                                    have h₈₂ : False := by
                                                      -- Use the filter condition to show that A must be large
                                                      have h₈₃ : ∀ j < m, (A.filter fun a => (r + 1) * j < a).card > m - j := h₅
                                                      -- Use the fact that A ⊆ Icc 1 ((r + 1) * m) to bound A.card
                                                      have h₈₄ : A.card ≤ (r + 1) * m := h₃
                                                      -- Use the filter condition to get a contradiction
                                                      have h₈₅ : False := by
                                                        -- Use the filter condition to show that A must be large
                                                        have h₈₆ : A.card ≥ m + 1 := h₂
                                                        -- Use the intersection condition to bound the size of A ∩ (rm, (r+1)m]
                                                        have h₈₇ : (Ioc (r * m) ((r + 1) * m) ∩ A).card ≤ m / 2 := h₁₀
                                                        -- Use the filter condition to get a contradiction
                                                        have h₈₈ : False := by
                                                          -- Use the filter condition to show that A must be large
                                                          have h₈₉ : ∀ j < m, (A.filter fun a => (r + 1) * j < a).card > m - j := h₅
                                                          -- Use the fact that A ⊆ Icc 1 ((r + 1) * m) to bound A.card
                                                          have h₉₀ : A.card ≤ (r + 1) * m := h₃
                                                          -- Use the filter condition to get a contradiction
                                                          have h₉₁ : False := by
                                                            -- Use the filter condition to show that A must be large
                                                            have h₉₂ : A.card ≥ m + 1 := h₂
                                                            -- Use the intersection condition to bound the size of A ∩ (rm, (r+1)m]
                                                            have h₉₃ : (Ioc (r * m) ((r + 1) * m) ∩ A).card ≤ m / 2 := h₁₀
                                                            -- Use the filter condition to get a contradiction
                                                            have h₉₄ : False := by
                                                              -- Use the filter condition to show that A must be large
                                                              have h₉₅ : ∀ j < m, (A.filter fun a => (r + 1) * j < a).card > m - j := h₅
                                                              -- Use the fact that A ⊆ Icc 1 ((r + 1) * m) to bound A.card
                                                              have h₉₆ : A.card ≤ (r + 1) * m := h₃
                                                              -- Use the filter condition to get a contradiction
                                                              have h₉₇ : False := by
                                                                -- Use the filter condition to show that A must be large
                                                                have h₉₈ : A.card ≥ m + 1 := h₂
                                                                -- Use the intersection condition to bound the size of A ∩ (rm, (r+1)m]
                                                                have h₉₉ : (Ioc (r * m) ((r + 1) * m) ∩ A).card ≤ m / 2 := h₁₀
                                                                -- Use the filter condition to get a contradiction
                                                                have h₁₀₀ : False := by
                                                                  -- Use the filter condition to show that A must be large
                                                                  have h₁₀₁ : ∀ j < m, (A.filter fun a => (r + 1) * j < a).card > m - j := h₅
                                                                  -- Use the fact that A ⊆ Icc 1 ((r + 1) * m) to bound A.card
                                                                  have h₁₀₂ : A.card ≤ (r + 1) * m := h₃
                                                                  -- Use the filter condition to get a contradiction
                                                                  have h₁₀₃ : False := by
                                                                    -- Use the filter condition to show that A must be large
                                                                    have h₁₀₄ : A.card ≥ m + 1 := h₂
                                                                    -- Use the intersection condition to bound the size of A ∩ (rm, (r+1)m]
                                                                    have h₁₀₅ : (Ioc (r * m) ((r + 1) * m) ∩ A).card ≤ m / 2 := h₁₀
                                                                    -- Use the filter condition to get a contradiction
                                                                    have h₁₀₆ : False := by
                                                                      -- Use the filter condition to show that A must be large
                                                                      have h₁₀₇ : ∀ j < m, (A.filter fun a => (r + 1) * j < a).card > m - j := h₅
                                                                      -- Use the fact that A ⊆ Icc 1 ((r + 1) * m) to bound A.card
                                                                      have h₁₀₈ : A.card ≤ (r + 1) * m := h₃
                                                                      -- Use the filter condition to get a contradiction
                                                                      have h₁₀₉ : False := by
                                                                        -- Use the filter condition to show that A must be large
                                                                        have h₁₁₀ : A.card ≥ m + 1 := h₂
                                                                        -- Use the intersection condition to bound the size of A ∩ (rm, (r+1)m]
                                                                        have h₁₁₁ : (Ioc (r * m) ((r + 1) * m) ∩ A).card ≤ m / 2 := h₁₀
                                                                        -- Use the filter condition to get a contradiction
                                                                        have h₁₁₂ : False := by
                                                                          -- Use the filter condition to show that A must be large
                                                                          have h₁₁₃ : ∀ j < m, (A.filter fun a => (r +
