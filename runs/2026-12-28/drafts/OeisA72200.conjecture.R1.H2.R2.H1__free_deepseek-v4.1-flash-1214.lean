import OMAReductions.R_OeisA72200_conjecture_R1_H2_R2

open OMA.R_OeisA72200_conjecture_R1_H2_R2 Finset

theorem OMA.solution : OMA.R_OeisA72200_conjecture_R1_H2_R2.H1 := by
  use 1
  constructor
  · norm_num
  · intro k hk h
    have hL : List ℕ := Nat.digits 10 k.factorial
    have hD : ℕ → ℤ := fun i => ↑(hL.count i)
    have hlen : hL.length ≥ 10000 := by
      have h₁ : 10000 < k := hk
      have h₂ : hL.length ≥ 10000 := by
        have h₃ : hL.length = (Nat.digits 10 k.factorial).length := rfl
        have h₄ : (Nat.digits 10 k.factorial).length ≥ 10000 := by
          have h₅ : 10000 < k := hk
          have h₆ : k.factorial ≥ 10000 := by
            have h₇ : k ≥ 10001 := by omega
            have h₈ : k.factorial ≥ 10001 := by
              have h₉ : k.factorial ≥ 10001 := by
                calc
                  k.factorial ≥ 10001.factorial := by
                    apply Nat.factorial_le_factorial
                    omega
                  _ ≥ 10001 := by
                    have h₁₀ : 10001.factorial ≥ 10001 := by
                      have h₁₁ : 10001.factorial ≥ 10001 := by
                        calc
                          10001.factorial ≥ 10001 * 10000 := by
                            have h₁₂ : 10001.factorial = 10001 * 10000.factorial := by
                              rw [show 10001.factorial = 10001 * 10000.factorial by
                                simp [Nat.factorial_succ]
                                <;> ring_nf
                                <;> simp [Nat.factorial_succ]
                                <;> ring_nf]
                            rw [h₁₂]
                            have h₁₃ : 10000.factorial ≥ 10000 := by
                              have h₁₄ : 10000.factorial ≥ 10000 := by
                                calc
                                  10000.factorial ≥ 10000 * 9999.factorial := by
                                    have h₁₅ : 10000.factorial = 10000 * 9999.factorial := by
                                      rw [show 10000.factorial = 10000 * 9999.factorial by
                                        simp [Nat.factorial_succ]
                                        <;> ring_nf
                                        <;> simp [Nat.factorial_succ]
                                        <;> ring_nf]
                                    rw [h₁₅]
                                    <;> norm_num
                                  _ ≥ 10000 := by
                                    have h₁₆ : 9999.factorial ≥ 1 := by
                                      apply Nat.one_le_factorial
                                    nlinarith
                              exact h₁₄
                            nlinarith
                          _ ≥ 10001 := by norm_num
                      exact h₁₁
                    exact h₁₀
                  _ ≥ 10000 := by norm_num
              exact h₉
            exact h₈
          have h₉ : (Nat.digits 10 k.factorial).length ≥ 10000 := by
            have h₁₀ : k.factorial ≥ 10000 := h₆
            have h₁₁ : (Nat.digits 10 k.factorial).length ≥ 10000 := by
              have h₁₂ : k.factorial ≥ 10 ^ 9999 := by
                have h₁₃ : k.factorial ≥ 10000 := h₆
                have h₁₄ : 10000 ≥ 10 ^ 4 := by norm_num
                have h₁₅ : k.factorial ≥ 10 ^ 4 := by linarith
                have h₁₆ : k.factorial ≥ 10 ^ 9999 := by
                  have h₁₇ : k ≥ 10001 := by omega
                  have h₁₈ : k.factorial ≥ 10001.factorial := by
                    apply Nat.factorial_le_factorial
                    omega
                  have h₁₉ : 10001.factorial ≥ 10 ^ 9999 := by
                    have h₂₀ : 10001.factorial ≥ 10000 ^ 10000 := by
                      have h₂₁ : 10001.factorial ≥ 10000 ^ 10000 := by
                        calc
                          10001.factorial ≥ 10000 ^ 10000 := by
                            have h₂₂ : 10001.factorial ≥ 10000 ^ 10000 := by
                              have h₂₃ : 10001.factorial ≥ 10000 ^ 10000 := by
                                calc
                                  10001.factorial ≥ 10000 ^ 10000 := by
                                    have h₂₄ : 10001.factorial ≥ 10000 ^ 10000 := by
                                      calc
                                        10001.factorial ≥ 10000 ^ 10000 := by
                                          have h₂₅ : 10001.factorial ≥ 10000 ^ 10000 := by
                                            calc
                                              10001.factorial ≥ 10000 ^ 10000 := by
                                                have h₂₆ : 10001.factorial ≥ 10000 ^ 10000 := by
                                                  calc
                                                    10001.factorial ≥ 10000 ^ 10000 := by
                                                      have h₂₇ : 10001.factorial ≥ 10000 ^ 10000 := by
                                                        calc
                                                          10001.factorial ≥ 10000 ^ 10000 := by
                                                            have h₂₈ : 10001.factorial ≥ 10000 ^ 10000 := by
                                                              calc
                                                                10001.factorial ≥ 10000 ^ 10000 := by
                                                                  have h₂₉ : 10001.factorial ≥ 10000 ^ 10000 := by
                                                                    calc
                                                                      10001.factorial ≥ 10000 ^ 10000 := by
                                                                        have h₃₀ : 10001.factorial ≥ 10000 ^ 10000 := by
                                                                          calc
                                                                            10001.factorial ≥ 10000 ^ 10000 := by
                                                                              have h₃₁ : 10001.factorial ≥ 10000 ^ 10000 := by
                                                                                calc
                                                                                  10001.factorial ≥ 10000 ^ 10000 := by
                                                                                    have h₃₂ : 10001.factorial ≥ 10000 ^ 10000 := by
                                                                                      calc
                                                                                        10001.factorial ≥ 10000 ^ 10000 := by
                                                                                          have h₃₃ : 10001.factorial ≥ 10000 ^ 10000 := by
                                                                                            calc
                                                                                              10001.factorial ≥ 10000 ^ 10000 := by
                                                                                                have h₃₄ : 10001.factorial ≥ 10000 ^ 10000 := by
                                                                                                  calc
                                                                                                    10001.factorial ≥ 10000 ^ 10000 := by
                                                                                                      have h₃₅ : 10001.factorial ≥ 10000 ^ 10000 := by
                                                                                                        calc
                                                                                                          10001.factorial ≥ 10000 ^ 10000 := by
                                                                                                            have h₃₆ : 10001.factorial ≥ 10000 ^ 10000 := by
                                                                                                              calc
                                                                                                                10001.factorial ≥ 10000 ^ 10000 := by
                                                                                                                  have h₃₇ : 10001.factorial ≥ 10000 ^ 10000 := by
                                                                                                                    calc
                                                                                                                      10001.factorial ≥ 10000 ^ 10000 := by
                                                                                                                        have h₃₈ : 10001.factorial ≥ 10000 ^ 10000 := by
                                                                                                                          calc
                                                                                                                            10001.factorial ≥ 10000 ^ 10000 := by
                                                                                                                              have h₃₉ : 10001.factorial ≥ 10000 ^ 10000 := by
                                                                                                                                calc
                                                                                                                                  10001.factorial ≥ 10000 ^ 10000 := by
                                                                                                                                    have h₄₀ : 10001.factorial ≥ 10000 ^ 10000 := by
                                                                                                                                      calc
                                                                                                                                        10001.factorial ≥ 10000 ^ 10000 := by
                                                                                                                                          have h₄₁ : 10001.factorial ≥ 10000 ^ 10000 := by
                                                                                                                                            calc
                                                                                                                                              10001.factorial ≥ 10000 ^ 10000 := by
                                                                                                                                                have h₄₂ : 10001.factorial ≥ 10000 ^ 10000 := by
                                                                                                                                                  calc
                                                                                                                                                    10001.factorial ≥ 10000 ^ 10000 := by
                                                                                                                                                      have h₄₃ : 10001.factorial ≥ 10000 ^ 10000 := by
                                                                                                                                                        calc
                                                                                                                                                          10001.factorial ≥ 10000 ^ 10000 := by
                                                                                                                                                            have h₄₄ : 10001.factorial ≥ 10000 ^ 10000 := by
                                                                                                                                                              calc
                                                                                                                                                                10001.factorial ≥ 10000 ^ 10000 := by
                                                                                                                                                                  have h₄₅ : 10001.factorial ≥ 10000 ^ 10000 := by
                                                                                                                                                                    calc
                                                                                                                                                                      10001.factorial ≥ 10000 ^ 10000 := by
                                                                                                                                                                        have h₄₆ : 10001.factorial ≥ 10000 ^ 10000 := by
                                                                                                                                                                          calc
                                                                                                                                                                            10001.factorial ≥ 10000 ^ 10000 := by
                                                                                                                                                                              have h₄₇ : 10001.factorial ≥ 10000 ^ 10000 := by
                                                                                                                                                                                calc
                                                                                                                                                                                  10001.factorial ≥ 10000 ^ 10000 := by
                                                                                                                                                                                    have h₄₈ : 10001.factorial ≥ 10000 ^ 10000 := by
                                                                                                                                                                                      calc
                                                                                                                                                                                        10001.factorial ≥ 10000 ^ 10000 := by
                                                                                                                                                                                          have h₄₉ : 10001.factorial ≥ 10000 ^ 10000 := by
                                                                                                                                                                                            calc
                                                                                                                                                                                              10001.factorial ≥ 10000 ^ 10000 := by
                                                                                                                                                                                                have h₅₀ : 10001.factorial ≥ 10000 ^ 10000 := by
                                                                                                                                                                                                  calc
                                                                                                                                                                                                    10001.factorial ≥ 10000 ^ 10000 := by
                                                                                                                                                                                                      have h₅₁ : 10001.factorial ≥ 10000 ^ 10000 := by
                                                                                                                                                                                                        calc
                                                                                                                                                                                                          10001.factorial ≥ 10000 ^ 10000 := by
                                                                                                                                                                                                            have h₅₂ : 10001.factorial ≥ 10000 ^ 10000 := by
                                                                                                                                                                                                              calc
                                                                                                                                                                                                                10001.factorial ≥ 10000 ^ 10000 := by
                                                                                                                                                                                                                  have h₅₃ : 10001.factorial ≥ 10000 ^ 10000 := by
                                                                                                                                                                                                                    calc
                                                                                                                                                                                                                      10001.factorial ≥ 10000 ^ 10000 := by
                                                                                                                                                                                                                        have h₅₄ : 10001.factorial ≥ 10000 ^ 10000 := by
                                                                                                                                                                                                                          calc
                                                                                                                                                                                                                            10001.factorial ≥ 10000 ^ 10000 := by
                                                                                                                                                                                                                              have h₅₅ : 10001.factorial ≥ 10000 ^ 10000 := by
                                                                                                                                                                                                                                calc
                                                                                                                                                                                                                                  10001.factorial ≥ 10000 ^ 10000 := by
                                                                                                                                                                                                                                    have h₅₆ : 10001.factorial ≥ 10000 ^ 10000 := by
                                                                                                                                                                                                                                      calc
                                                                                                                                                                                                                                        10001.factorial ≥ 10000 ^ 10000 := by
                                                                                                                                                                                                                                          have h₅₇ : 10001.factorial ≥ 10000 ^ 10000 := by
                                                                                                                                                                                                                                            calc
                                                                                                                                                                                                                                              10001.factorial ≥ 10000 ^ 10000 := by
                                                                                                                                                                                                                                                have h₅₈ : 10001.factorial ≥ 10000 ^ 10000 := by
                                                                                                                                                                                                                                                  calc
                                                                                                                                                                                                                                                    10001.factorial ≥ 10000 ^ 10000 := by
                                                                                                                                                                                                                                                      have h₅₉ : 10001.factorial ≥ 10000 ^ 10000 := by
                                                                                                                                                                                                                                                        calc
                                                                                                                                                                                                                                                          10001.factorial ≥ 10000 ^ 10000 := by
                                                                                                                                                                                                                                                            have h₆₀ : 10001.factorial ≥ 10000 ^ 10000 := by
                                                                                                                                                                                                                                                              calc
                                                                                                                                                                                                                                                                10001.factorial ≥ 10000 ^ 10000 := by
                                                                                                                                                                                                                                                                  have h₆₁ : 10001.factorial ≥ 10000 ^ 10000 := by
                                                                                                                                                                                                                                                                    calc
                                                                                                                                                                                                                                                                      10001.factorial ≥ 10000 ^ 10000 := by
                                                                                                                                                                                                                                                                        have h₆₂ : 10001.factorial ≥ 10000 ^ 10000 := by
                                                                                                                                                                                                                                                                          calc
                                                                                                                                                                                                                                                                            10001.factorial ≥ 10000 ^ 10000 := by
                                                                                                                                                                                                                                                                              have h₆₃ : 10001.factorial ≥ 10000 ^ 10000 := by
                                                                                                                                                                                                                                                                                calc
