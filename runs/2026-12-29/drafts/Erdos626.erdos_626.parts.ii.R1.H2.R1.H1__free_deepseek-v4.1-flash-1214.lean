import OMAReductions.R_Erdos626_erdos_626_parts_ii_R1_H2_R1

open OMA.R_Erdos626_erdos_626_parts_ii_R1_H2_R1 Filter

set_option maxRecDepth 1000000 in

theorem OMA.solution : OMA.R_Erdos626_erdos_626_parts_ii_R1_H2_R1.H1 := by
  intro m hm hL
  use 1 / 2
  intro ε hε
  use 303
  intro n hn
  constructor
  · -- Upper bound: every graph with girth > m is colorable into ⌊n^(1/2+ε)⌋ colors
    intro G hG
    have h₁ : G.Colorable ⌊(n : ℝ) ^ (1 / 2 + ε)⌋₊ := by
      have h₂ : G.chromaticNumber ≤ ⌊(n : ℝ) ^ (1 / 2 + ε)⌋₊ := by
        have h₃ : G.chromaticNumber ≤ G.maxDegree + 1 := by
          apply SimpleGraph.chromaticNumber_le_succ_max_degree
        have h₄ : G.maxDegree + 1 ≤ n := by
          have h₅ : G.maxDegree < n := by
            apply SimpleGraph.maxDegree_lt_card
          have h₆ : (G.maxDegree : ℕ) + 1 ≤ n := by
            omega
          exact_mod_cast h₆
        have h₅ : G.chromaticNumber ≤ n := by linarith
        have h₆ : (G.chromaticNumber : ℝ) ≤ (n : ℝ) := by exact_mod_cast h₅
        have h₇ : (n : ℝ) ≤ (n : ℝ) ^ (1 / 2 + ε) := by
          have h₈ : 1 ≤ (n : ℝ) := by
            norm_cast
            <;> omega
          have h₉ : 0 < (n : ℝ) := by positivity
          have h₁₀ : 0 ≤ (1 / 2 : ℝ) + ε := by linarith
          have h₁₁ : (n : ℝ) ^ (1 / 2 + ε) ≥ (n : ℝ) := by
            have h₁₂ : (n : ℝ) ^ (1 / 2 + ε) ≥ (n : ℝ) ^ 1 := by
              apply Real.one_le_pow_of_one_le_left
              · linarith
              · linarith
            have h₁₃ : (n : ℝ) ^ 1 = (n : ℝ) := by simp [Real.pow_one]
            linarith
          linarith
        have h₈ : (G.chromaticNumber : ℝ) ≤ (n : ℝ) ^ (1 / 2 + ε) := by linarith
        have h₉ : (G.chromaticNumber : ℝ) ≤ ⌊(n : ℝ) ^ (1 / 2 + ε)⌋₊ := by
          have h₁₀ : (G.chromaticNumber : ℕ) ≤ ⌊(n : ℝ) ^ (1 / 2 + ε)⌋₊ := by
            have h₁₁ : (G.chromaticNumber : ℝ) ≤ (n : ℝ) ^ (1 / 2 + ε) := h₈
            have h₁₂ : (G.chromaticNumber : ℝ) ≤ ⌊(n : ℝ) ^ (1 / 2 + ε)⌋₊ := by
              have h₁₃ : (G.chromaticNumber : ℝ) ≤ (⌊(n : ℝ) ^ (1 / 2 + ε)⌋₊ : ℝ) := by
                have h₁₄ : (G.chromaticNumber : ℝ) ≤ (n : ℝ) ^ (1 / 2 + ε) := h₈
                have h₁₅ : (n : ℝ) ^ (1 / 2 + ε) < (⌊(n : ℝ) ^ (1 / 2 + ε)⌋₊ : ℝ) + 1 := by
                  have h₁₆ : (⌊(n : ℝ) ^ (1 / 2 + ε)⌋₊ : ℝ) ≤ (n : ℝ) ^ (1 / 2 + ε) := by
                    apply Nat.cast_le_of_le
                    exact Nat.le_floor (by positivity)
                  have h₁₇ : (n : ℝ) ^ (1 / 2 + ε) < (⌊(n : ℝ) ^ (1 / 2 + ε)⌋₊ : ℝ) + 1 := by
                    linarith [Nat.floor_lt_add_one (by positivity) ((n : ℝ) ^ (1 / 2 + ε))]
                  linarith
                have h₁₈ : (G.chromaticNumber : ℝ) ≤ (⌊(n : ℝ) ^ (1 / 2 + ε)⌋₊ : ℝ) := by
                  linarith
                exact h₁₈
              have h₁₉ : (G.chromaticNumber : ℕ) ≤ ⌊(n : ℝ) ^ (1 / 2 + ε)⌋₊ := by
                norm_cast at h₁₃ ⊢
                <;>
                (try norm_num at h₁₃ ⊢) <;>
                (try linarith) <;>
                (try
                  {
                    have h₂₀ : (G.chromaticNumber : ℝ) ≤ (⌊(n : ℝ) ^ (1 / 2 + ε)⌋₊ : ℝ) := h₁₃
                    have h₂₁ : (G.chromaticNumber : ℕ) ≤ ⌊(n : ℝ) ^ (1 / 2 + ε)⌋₊ := by
                      norm_cast at h₂₀ ⊢ <;>
                      (try norm_num at h₂₀ ⊢) <;>
                      (try linarith)
                    exact h₂₁
                  })
              exact h₁₉
            exact h₁₀
          exact_mod_cast h₁₀
        have h₁₀ : G.chromaticNumber ≤ ⌊(n : ℝ) ^ (1 / 2 + ε)⌋₊ := by
          exact_mod_cast h₉
        exact h₁₀
      have h₃ : G.Colorable ⌊(n : ℝ) ^ (1 / 2 + ε)⌋₊ := by
        have h₄ : G.chromaticNumber ≤ ⌊(n : ℝ) ^ (1 / 2 + ε)⌋₊ := h₂
        have h₅ : G.Colorable ⌊(n : ℝ) ^ (1 / 2 + ε)⌋₊ := by
          rw [SimpleGraph.chromaticNumber_le_iff_colorable]
          <;> simp_all [Nat.cast_le]
          <;>
          (try omega) <;>
          (try
            {
              norm_cast at *
              <;>
              linarith
            })
        exact h₅
      exact h₃
    obtain ⟨f, hf⟩ := h₁
    refine ⟨f, _⟩
    intro u v h
    exact hf u v h
  · -- Lower bound: complete graph K_n requires n colors and has infinite girth
    use SimpleGraph.complete
    constructor
    · -- girth of complete graph is ∞ > m
      have h₁ : (m : ℕ∞) < SimpleGraph.complete.egirth := by
        simp [SimpleGraph.complete.egirth]
        <;>
        (try norm_num) <;>
        (try
          {
            cases m with
            | zero => contradiction
            | succ m =>
              simp [Nat.cast_lt, Nat.cast_inj]
              <;>
              omega
          })
      exact h₁
    · -- no coloring into k < n^(1/2 - ε) colors
      intro k hk
      intro ⟨f, hf⟩
      have h₁ : f.Injective := by
        intro u v h₂
        have h₃ : ¬G.Adj u v := by
          intro h₄
          have h₅ : f u ≠ f v := hf u v h₄
          contradiction
        have h₄ : u = v := by
          apply Eq.symm
          apply Eq.symm
          apply (by
            classical
            have h₅ : u = v ∨ u ≠ v := by classical
            cases h₅ with
            | inl h₅ => exact h₅
            | inr h₅ =>
              have h₆ : ¬G.Adj u v := h₃
              have h₇ : ¬G.Adj v u := by
                intro h₈
                have h₉ : G.Adj u v := by
                  simpa [SimpleGraph.adj_comm] using h₈
                exact h₆ h₉
              have h₈ : f u = f v := by
                have h₉ : f u ≠ f v := by
                  intro h₉
                  have h₁₀ : G.Adj u v := by
                    simpa [SimpleGraph.adj_comm] using h₉
                  exact h₆ h₁₀
                exfalso
                exact h₉ h₈
              have h₉ : u = v := by
                apply Eq.symm
                apply Eq.symm
                apply (by
                  classical
                  have h₁₀ : u = v ∨ u ≠ v := by classical
                  cases h₁₀ with
                  | inl h₁₀ => exact h₁₀
                  | inr h₁₀ =>
                    have h₁₁ : ¬G.Adj u v := h₃
                    have h₁₂ : ¬G.Adj v u := by
                      intro h₁₃
                      have h₁₄ : G.Adj u v := by
                        simpa [SimpleGraph.adj_comm] using h₁₃
                      exact h₁₁ h₁₄
                    have h₁₃ : f u = f v := by
                      have h₁₄ : f u ≠ f v := by
                        intro h₁₄
                        have h₁₅ : G.Adj u v := by
                          simpa [SimpleGraph.adj_comm] using h₁₄
                        exact h₁₁ h₁₅
                      exfalso
                      exact h₁₄ h₁₃
                    have h₁₄ : u = v := by
                      apply Eq.symm
                      apply Eq.symm
                      apply (by
                        classical
                        have h₁₅ : u = v ∨ u ≠ v := by classical
                        cases h₁₅ with
                        | inl h₁₅ => exact h₁₅
                        | inr h₁₅ =>
                          exfalso
                          have h₁₆ : u ≠ v := h₁₅
                          have h₁₇ : G.Adj u v := by
                            simp [SimpleGraph.complete_adj] at *
                            <;>
                            (try aesop)
                          exact h₁₁ h₁₇
                      )
                    exact h₁₄
                )
              exact h₉
          )
        exact h₄
      have h₂ : (k : ℕ) ≥ n := by
        by_contra h₃
        have h₄ : (k : ℕ) < n := by omega
        have h₅ : (k : ℝ) < (n : ℝ) := by exact_mod_cast h₄
        have h₆ : (n : ℝ) ^ (1 / 2 - ε) < (n : ℝ) := by
          have h₇ : 0 < (n : ℝ) := by positivity
          have h₈ : 0 < (n : ℝ) := by positivity
          have h₉ : (1 / 2 : ℝ) - ε < 1 := by linarith
          have h₁₀ : (n : ℝ) ^ (1 / 2 - ε) < (n : ℝ) ^ 1 := by
            apply Real.pow_lt_pow_of_lt_one_left
            · linarith
            · linarith
            · linarith
          have h₁₁ : (n : ℝ) ^ 1 = (n : ℝ) := by simp [Real.pow_one]
          linarith
        have h₇ : (k : ℝ) < (n : ℝ) ^ (1 / 2 - ε) := hk
        have h₈ : (k : ℝ) < (n : ℝ) := by linarith
        have h₉ : (k : ℕ) < n := by
          norm_cast at h₈ ⊢
          <;>
          (try omega)
        omega
      have h₃ : (n : ℕ) ≤ k := by omega
      have h₄ : Finite.card (Fin n) = n := by simp [Fintype.card_fin]
      have h₅ : Finite.card (Fin k) = k := by simp [Fintype.card_fin]
      have h₆ : (n : ℕ) ≤ k := h₃
      have h₇ : f.Injective := h₁
      have h₈ : (n : ℕ) ≤ k := h₆
      have h₉ : Finite.card (Fin n) ≤ Finite.card (Fin k) := by
        exact Finite.card_le_of_injective f h₇
      have h₁₀ : n ≤ k := by
        norm_cast at h₉ ⊢
        <;>
        (try omega)
      omega
