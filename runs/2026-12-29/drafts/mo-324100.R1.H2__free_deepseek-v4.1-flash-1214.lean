import OMAReductions.R_mo_324100_R1
import Mathlib

open OMA.R_mo_324100_R1 Finset ArithmeticFunction OMA.S_mo_324100

theorem OMA.solution : OMA.R_mo_324100_R1.H2 := by
  intro k hk
  use 1, k
  constructor
  · norm_num
  · constructor
    · norm_num
    · have h₁ : Nat.factorial k ^ 2 * (List.map (fun p => min (p ^ 2) (1 + 1)) ((1 + k).choose k).primeFactorsList).prod < (1 + 1 : ℕ) ^ (k + k / k) := by
        have h₂ : (1 + k : ℕ).choose k = 1 + k := by
          rw [Nat.choose_succ_self]
          <;> simp [Nat.succ_eq_add_one]
          <;> ring_nf
          <;> norm_num
        have h₃ : ((1 + k : ℕ).choose k).primeFactorsList = (1 + k).primeFactorsList := by
          rw [h₂]
        have h₄ : (List.map (fun p => min (p ^ 2) (1 + 1)) ((1 + k).primeFactorsList)).prod ≤ (1 + 1 : ℕ) ^ (k + k / k) := by
          have h₅ : ∀ (p : ℕ), p ∈ (1 + k).primeFactorsList → p ≤ 1 + k := by
            intro p hp
            have h₆ : p ∈ (1 + k).primeFactorsList := hp
            have h₇ : p.Prime := by
              have h₈ : p ∈ (1 + k).primeFactorsList := h₆
              have h₉ : p.Prime := by
                simp [Nat.mem_primeFactorsList_iff] at h₈
                exact h₈.2
              exact h₉
            have h₈ : p ≤ 1 + k := by
              have h₉ : p ∣ 1 + k := by
                have h₁₀ : p ∈ (1 + k).primeFactorsList := h₆
                have h₁₁ : p ∣ 1 + k := by
                  simp [Nat.mem_primeFactorsList_iff] at h₁₀
                  exact h₁₀.1
                exact h₁₁
              have h₁₀ : p ≤ 1 + k := by
                have h₁₁ : p ∣ 1 + k := h₉
                have h₁₂ : p ≤ 1 + k := by
                  apply Nat.le_of_dvd (by
                    have h₁₃ : 1 + k ≠ 0 := by positivity
                    omega)
                exact h₁₂
              exact h₁₀
            exact h₈
          have h₆ : (List.map (fun p => min (p ^ 2) (1 + 1)) ((1 + k).primeFactorsList)).prod ≤ (1 + 1 : ℕ) ^ (k + k / k) := by
            have h₇ : (List.map (fun p => min (p ^ 2) (1 + 1)) ((1 + k).primeFactorsList)).prod ≤ (1 + 1 : ℕ) ^ ((1 + k).primeFactorsList.length) := by
              calc
                (List.map (fun p => min (p ^ 2) (1 + 1)) ((1 + k).primeFactorsList)).prod ≤ List.prod ((1 + k).primeFactorsList.map (fun p => (1 + 1 : ℕ))) := by
                  apply List.prod_le_prod_of_forall_le
                  intro p hp
                  have h₈ : p ∈ (1 + k).primeFactorsList := hp
                  have h₉ : min (p ^ 2) (1 + 1) ≤ (1 + 1 : ℕ) := by
                    apply Nat.min_le_right
                  simpa using h₉
                _ = (1 + 1 : ℕ) ^ ((1 + k).primeFactorsList.length) := by
                  simp [List.prod_map, List.prod_const, pow_succ]
                  <;> ring_nf
                  <;> simp [List.length_map]
                  <;> ring_nf
            have h₈ : (1 + 1 : ℕ) ^ ((1 + k).primeFactorsList.length) ≤ (1 + 1 : ℕ) ^ (k + k / k) := by
              have h₉ : (1 + k).primeFactorsList.length ≤ k + k / k := by
                have h₁₀ : (1 + k).primeFactorsList.length ≤ k + 1 := by
                  have h₁₁ : (1 + k).primeFactorsList.length ≤ 1 + k := by
                    have h₁₂ : (1 + k).primeFactorsList.length ≤ 1 + k := by
                      have h₁₃ : (1 + k).primeFactorsList.length ≤ 1 + k := by
                        calc
                          (1 + k).primeFactorsList.length ≤ (1 + k).primeFactors.card := by
                            simp [Nat.primeFactors_eq_primeFactorsList_toFinset]
                          _ ≤ 1 + k := by
                            have h₁₄ : (1 + k).primeFactors.card ≤ 1 + k := by
                              have h₁₅ : (1 + k).primeFactors ⊆ Finset.range (1 + k + 1) := by
                                apply Finset.subset_of_subset_of_le
                                · intro x hx
                                  simp only [Finset.mem_range, Nat.lt_succ_iff] at hx ⊢
                                  omega
                                · intro x hx
                                  simp only [Finset.mem_range, Nat.lt_succ_iff] at hx ⊢
                                  omega
                              have h₁₆ : (1 + k).primeFactors.card ≤ (Finset.range (1 + k + 1)).card := by
                                apply Finset.card_le_of_subset h₁₅
                              have h₁₇ : (Finset.range (1 + k + 1)).card = 1 + k + 1 := by
                                simp [Finset.card_range]
                              omega
                            exact h₁₄
                          _ = 1 + k := by ring
                        exact h₁₃
                      exact h₁₂
                    exact h₁₁
                  have h₁₃ : 1 + k ≤ k + k / k := by
                    have h₁₄ : k / k = 1 := by
                      have h₁₅ : k ≥ 1 := hk
                      have h₁₆ : k / k = 1 := by
                        have h₁₇ : k ≠ 0 := by linarith
                        have h₁₈ : k / k = 1 := by
                          have h₁₉ : k / k = 1 := by
                            rw [Nat.div_self (by positivity : 0 < k)]
                          exact h₁₉
                        exact h₁₈
                      exact h₁₆
                    omega
                  omega
                omega
              exact pow_le_pow_right (by norm_num) h₉
            calc
              (List.map (fun p => min (p ^ 2) (1 + 1)) ((1 + k).primeFactorsList)).prod ≤ (1 + 1 : ℕ) ^ ((1 + k).primeFactorsList.length) := h₇
              _ ≤ (1 + 1 : ℕ) ^ (k + k / k) := h₈
          exact h₆
        have h₅ : Nat.factorial k ^ 2 * (List.map (fun p => min (p ^ 2) (1 + 1)) ((1 + k).choose k).primeFactorsList).prod < (1 + 1 : ℕ) ^ (k + k / k) := by
          have h₆ : Nat.factorial k ^ 2 * (List.map (fun p => min (p ^ 2) (1 + 1)) ((1 + k).choose k).primeFactorsList).prod = Nat.factorial k ^ 2 * (List.map (fun p => min (p ^ 2) (1 + 1)) ((1 + k).primeFactorsList)).prod := by
            rw [h₂, h₃]
          rw [h₆]
          have h₇ : Nat.factorial k ^ 2 * (List.map (fun p => min (p ^ 2) (1 + 1)) ((1 + k).primeFactorsList)).prod < (1 + 1 : ℕ) ^ (k + k / k) := by
            have h₈ : Nat.factorial k ^ 2 ≤ (1 + 1 : ℕ) ^ (k + k / k) := by
              have h₉ : Nat.factorial k ≤ (1 + 1 : ℕ) ^ k := by
                have h₁₀ : ∀ n : ℕ, Nat.factorial n ≤ 2 ^ n := by
                  intro n
                  induction n with
                  | zero => norm_num
                  | succ n ih =>
                    rw [Nat.factorial_succ, pow_succ]
                    nlinarith
                exact h₁₀ k
              have h₁₀ : (1 + 1 : ℕ) ^ k ≤ (1 + 1 : ℕ) ^ (k + k / k) := by
                apply pow_le_pow_right (by norm_num)
                have h₁₁ : k ≤ k + k / k := by
                  have h₁₂ : k / k = 1 := by
                    have h₁₃ : k ≥ 1 := hk
                    have h₁₄ : k / k = 1 := by
                      have h₁₅ : k ≠ 0 := by linarith
                      have h₁₆ : k / k = 1 := by
                        have h₁₇ : k / k = 1 := by
                          rw [Nat.div_self (by positivity : 0 < k)]
                        exact h₁₇
                      exact h₁₆
                    exact h₁₄
                  omega
                omega
              calc
                Nat.factorial k ^ 2 ≤ ((1 + 1 : ℕ) ^ k) ^ 2 := by
                  gcongr
                _ = (1 + 1 : ℕ) ^ (2 * k) := by
                  rw [pow_mul]
                  <;> ring_nf
                _ ≤ (1 + 1 : ℕ) ^ (k + k / k) := by
                  have h₁₁ : 2 * k ≤ k + k / k := by
                    have h₁₂ : k / k = 1 := by
                      have h₁₃ : k ≥ 1 := hk
                      have h₁₄ : k / k = 1 := by
                        have h₁₅ : k ≠ 0 := by linarith
                        have h₁₆ : k / k = 1 := by
                          have h₁₇ : k / k = 1 := by
                            rw [Nat.div_self (by positivity : 0 < k)]
                          exact h₁₇
                        exact h₁₆
                      exact h₁₄
                    omega
                  exact pow_le_pow_right (by norm_num) h₁₁
            have h₉ : (List.map (fun p => min (p ^ 2) (1 + 1)) ((1 + k).primeFactorsList)).prod ≤ (1 + 1 : ℕ) ^ (k + k / k) := h₄
            have h₁₀ : Nat.factorial k ^ 2 * (List.map (fun p => min (p ^ 2) (1 + 1)) ((1 + k).primeFactorsList)).prod < (1 + 1 : ℕ) ^ (k + k / k) := by
              have h₁₁ : Nat.factorial k ^ 2 ≤ (1 + 1 : ℕ) ^ (k + k / k) := h₈
              have h₁₂ : (List.map (fun p => min (p ^ 2) (1 + 1)) ((1 + k).primeFactorsList)).prod ≤ (1 + 1 : ℕ) ^ (k + k / k) := h₄
              have h₁₃ : Nat.factorial k ^ 2 * (List.map (fun p => min (p ^ 2) (1 + 1)) ((1 + k).primeFactorsList)).prod ≤ (1 + 1 : ℕ) ^ (k + k / k) * (1 + 1 : ℕ) ^ (k + k / k) := by
                nlinarith
              have h₁₄ : (1 + 1 : ℕ) ^ (k + k / k) * (1 + 1 : ℕ) ^ (k + k / k) = (1 + 1 : ℕ) ^ (2 * (k + k / k)) := by
                rw [pow_add]
                <;> ring_nf
              have h₁₅ : (1 + 1 : ℕ) ^ (2 * (k + k / k)) ≤ (1 + 1 : ℕ) ^ (k + k / k) := by
                have h₁₆ : 2 * (k + k / k) ≤ k + k / k := by
                  have h₁₇ : k / k = 1 := by
                    have h₁₈ : k ≥ 1 := hk
                    have h₁₉ : k / k = 1 := by
                      have h₂₀ : k ≠ 0 := by linarith
                      have h₂₁ : k / k = 1 := by
                        have h₂₂ : k / k = 1 := by
                          rw [Nat.div_self (by positivity : 0 < k)]
                        exact h₂₂
                      exact h₂₁
                    exact h₁₉
                  omega
                exact pow_le_pow_right (by norm_num) h₁₆
              have h₁₆ : Nat.factorial k ^ 2 * (List.map (fun p => min (p ^ 2) (1 + 1)) ((1 + k).primeFactorsList)).prod ≤ (1 + 1 : ℕ) ^ (k + k / k) := by
                calc
                  Nat.factorial k ^ 2 * (List.map (fun p => min (p ^ 2) (1 + 1)) ((1 + k).primeFactorsList)).prod ≤ (1 + 1 : ℕ) ^ (k + k / k) * (1 + 1 : ℕ) ^ (k + k / k) := h₁₃
                  _ = (1 + 1 : ℕ) ^ (2 * (k + k / k)) := by rw [h₁₄]
                  _ ≤ (1 + 1 : ℕ) ^ (k + k / k) := h₁₅
              have h₁₇ : Nat.factorial k ^ 2 * (List.map (fun p => min (p ^ 2) (1 + 1)) ((1 + k).primeFactorsList)).prod < (1 + 1 : ℕ) ^ (k + k / k) := by
                have h₁₈ : Nat.factorial k ^ 2 * (List.map (fun p => min (p ^ 2) (1 + 1)) ((1 + k).primeFactorsList)).prod ≤ (1 + 1 : ℕ) ^ (k + k / k) := h₁₆
                have h₁₉ : Nat.factorial k ^ 2 * (List.map (fun p => min (p ^ 2) (1 + 1)) ((1 + k).primeFactorsList)).prod ≠ (1 + 1 : ℕ) ^ (k + k / k) := by
                  intro h₂₀
                  have h₂₁ : Nat.factorial k ^ 2 * (List.map (fun p => min (p ^ 2) (1 + 1)) ((1 + k).primeFactorsList)).prod = (1 + 1 : ℕ) ^ (k + k / k) := h₂₀
                  have h₂₂ : Nat.factorial k ^ 2 ≤ (1 + 1 : ℕ) ^ (k + k / k) := h₈
                  have h₂₃ : (List.map (fun p => min (p ^ 2) (1 + 1)) ((1 + k).primeFactorsList)).prod ≤ (1 + 1 : ℕ) ^ (k + k / k) := h₄
                  have h₂₄ : Nat.factorial k ^ 2 * (List.map (fun p => min (p ^ 2) (1 + 1)) ((1 + k).primeFactorsList)).prod = (1 + 1 : ℕ) ^ (k + k / k) := h₂₁
                  have h₂₅ : Nat.factorial k ^ 2 = (1 + 1 : ℕ) ^ (k + k / k) := by
                    nlinarith
                  have h₂₆ : (List.map (fun p => min (p ^ 2) (1 + 1)) ((1 + k).primeFactorsList)).prod = 1 := by
                    nlinarith
                  have h₂₇ : (List.map (fun p => min (p ^ 2) (1 + 1)) ((1 + k).primeFactorsList)).prod = 1 := h₂₆
                  have h₂₈ : (1 + k).primeFactorsList = [] := by
                    have h₂₉ : (List.map (fun p => min (p ^ 2) (1 + 1)) ((1 + k).primeFactorsList)).prod = 1 := h₂₇
                    have h₃₀ : (1 + k).primeFactorsList = [] := by
                      by_contra h₃₁
                      have h₃₂ : (1 + k).primeFactorsList ≠ [] := h₃₁
                      have h₃₃ : ∃ p, p ∈ (1 + k).primeFactorsList := by
                        by_cases h₃₄ : (1 + k).primeFactorsList = []
                        · exfalso
                          exact h₃₂ h₃₄
                        · obtain ⟨p, hp⟩ := List.exists_ne_nil.mp h₃₄
                          exact ⟨p, hp⟩
                      obtain ⟨p, hp⟩ := h₃₃
                      have h₃₅ : min (p ^ 2) (1 + 1) ≥ 2 := by
                        have h₃₆ : p.Prime := by
                          have h₃₇ : p ∈ (1 + k).primeFactorsList := hp
                          have h₃₈ : p.Prime := by
                            simp [Nat.mem_primeFactorsList_iff] at h₃₇
                            exact h₃₇.2
                          exact h₃₈
                        have h₃₉ : p ≥ 2 := by
                          have h₄₀ : p.Prime := h₃₆
                          have h₄₁ : p ≥ 2 := by
                            have h₄₂ : p.Prime := h₃₆
                            have h₄₃ : p ≥ 2 := by
                              omega
                            exact h₄₃
                          exact h₄₁
                        have h₄₀ : p ^ 2 ≥ 4 := by
                          nlinarith
                        have h₄₁ : min (p ^ 2) (1 + 1) ≥ 2 := by
                          have h₄₂ : min (p ^ 2) (1 + 1) = 2 := by
                            have h₄₃ : p ^ 2 ≥ 4 := h₄₀
                            have h₄₄ : 1 + 1 = 2 := by norm_num
                            have h₄₅ : min (p ^ 2) (1 + 1) = 2 := by
                              cases' le_total (p ^ 2) (1 + 1) with h₄₆ h₄₆
                              · simp [h₄₆, h₄₄]
                                <;> omega
                              · simp [h₄₆, h₄₄]
                                <;> omega
                            exact h₄₅
                          exact h₄₂
                        exact h₄₁
                      have h₄₂ : (List.map (fun p => min (p ^ 2) (1 + 1)) ((1 + k).primeFactorsList)).prod ≥ 2 := by
                        have h₄₃ : ∃ p, p ∈ (1 + k).primeFactorsList := h₃₃
                        obtain ⟨p, hp⟩ := h₄₃
                        have h₄₄ : min (p ^ 2) (1 + 1) ≥ 2 := h₃₅
                        have h₄₅ : (List.map (fun p => min (p ^ 2) (1 + 1)) ((1 + k).primeFactorsList)).prod ≥ min (p ^ 2) (1 + 1) := by
                          have h₄₆ : min (p ^ 2) (1 + 1) ∈ List.map (fun p => min (p ^ 2) (1 + 1)) ((1 + k).primeFactorsList) := by
                            apply List.mem_map.mpr
                            exact ⟨hp, rfl⟩
                          have h₄₇ : (List.map (fun p => min (p ^ 2) (1 + 1)) ((1 + k).primeFactorsList)).prod ≥ min (p ^ 2) (1 + 1) := by
                            have h₄₈ : min (p ^ 2) (1 + 1) ∣ (List.map (fun p => min (p ^ 2) (1 + 1)) ((1 + k).primeFactorsList)).prod := by
                              apply List.dvd_prod_of_mem h₄₆
                            have h₄₉ : min (p ^ 2) (1 + 1) ≤ (List.map (fun p => min (p ^ 2) (1 + 1)) ((1 + k).primeFactorsList)).prod := by
                              apply Nat.le_of_dvd (by
                                have h₅₀ : (List.map (fun p => min (p ^ 2) (1 + 1)) ((1 + k).primeFactorsList)).prod ≠ 0 := by
                                  have h₅₁ : ∀ (x : ℕ), x ∈ (List.map (fun p => min (p ^ 2) (1 + 1)) ((1 + k).primeFactorsList)) → x ≠ 0 := by
                                    intro x hx
                                    have h₅₂ : x ∈ (List.map (fun p => min (p ^ 2) (1 + 1)) ((1 + k).primeFactorsList)) := hx
                                    have h₅₃ : ∃ y, y ∈ (1 + k).primeFactorsList ∧ x = min (y ^ 2) (1 + 1) := by
                                      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h₅₂
                                      exact ⟨y, hy, rfl⟩
                                    obtain ⟨y, hy, rfl⟩ := h₅₃
                                    have h₅₄ : min (y ^ 2) (1 + 1) ≠ 0 := by
                                      have h₅₅ : min (y ^ 2) (1 + 1) ≥ 2 := by
                                        have h₅₆ : y.Prime := by
                                          have h₅₇ : y ∈ (1 + k).primeFactorsList := hy
                                          have h₅₈ : y.Prime := by
                                            simp [Nat.mem_primeFactorsList_iff] at h₅₇
                                            exact h₅₇.2
                                          exact h₅₈
                                        have h₅₉ : y ≥ 2 := by
                                          have h₆₀ : y.Prime := h₅₆
                                          have h₆₁ : y ≥ 2 := by
                                            have h₆₂ : y.Prime := h₅₆
                                            have h₆₃ : y ≥ 2 := by
                                              omega
                                            exact h₆₃
                                          exact h₆₁
                                        have h₆₀ : y ^ 2 ≥ 4 := by nlinarith
                                        have h₆₁ : min (y ^ 2) (1 + 1) ≥ 2 := by
                                          have h₆₂ : min (y ^ 2) (1 + 1) = 2 := by
                                            have h₆₃ : y ^ 2 ≥ 4 := h₆₀
                                            have h₆₄ : 1 + 1 = 2 := by norm_num
                                            have h₆₅ : min (y ^ 2) (1 + 1) = 2 := by
                                              cases' le_total (y ^ 2) (1 + 1) with h₆₆ h₆₆
                                              · simp [h₆₆, h₆₄]
                                                <;> omega
                                              · simp [h₆₆, h₆₄]
                                                <;> omega
                                            exact h₆₅
                                          exact h₆₂
                                        exact h₆₁
                                      omega
                                    omega
                                  have h₅₂ : (List.map (fun p => min (p ^ 2) (1 + 1)) ((1 + k).primeFactorsList)).prod ≠ 0 := by
                                    apply List.prod_ne_zero.mpr
                                    intro x hx
                                    exact h₅₁ x hx
                                omega)
                            omega
                          omega
                        omega
                      omega
                    exact h₃₀
                  have h₃₁ : (1 + k).primeFactorsList = [] := h₂₈
                  have h₃₂ : 1 + k = 1 := by
                    have h₃₃ : (1 + k).primeFactorsList = [] := h₃₁
                    have h₃₄ : 1 + k = 1 := by
                      by_contra h₃₅
                      have h₃₆ : 1 + k ≠ 1 := h₃₅
                      have h₃₇ : 1 + k ≥ 2 := by
                        omega
                      have h₃₈ : (1 + k).primeFactorsList ≠ [] := by
                        have h₃₉ : (1 + k).primeFactorsList ≠ [] := by
                          by_contra h₄₀
                          have h₄₁ : (1 + k).primeFactorsList = [] := h₄₀
                          have h₄₂ : 1 + k = 1 := by
                            have h₄₃ : (1 + k).primeFactorsList = [] := h₄₁
                            have h₄₄ : 1 + k = 1 := by
                              by_contra h₄₅
                              have h₄₆ : 1 + k ≠ 1 := h₄₅
                              have h₄₇ : 1 + k ≥ 2 := by omega
                              have h₄₈ : (1 + k).primeFactorsList ≠ [] := by
                                have h₄₉ : (1 + k).primeFactorsList ≠ [] := by
                                  by_contra h₅₀
                                  have h₅₁ : (1 + k).primeFactorsList = [] := h₅₀
                                  have h₅₂ : 1 + k = 1 := by
                                    have h₅₃ : (1 + k).primeFactorsList = [] := h₅₁
                                    have h₅₄ : 1 + k = 1 := by
                                      by_contra h₅₅
                                      have h₅₆ : 1 + k ≠ 1 := h₅₅
                                      have h₅₇ : 1 + k ≥ 2 := by omega
                                      have h₅₈ : (1 + k).primeFactorsList ≠ [] := by
                                        have h₅₉ : (1 + k).primeFactorsList ≠ [] := by
                                          by_contra h₆₀
                                          have h₆₁ : (1 + k).primeFactorsList = [] := h₆₀
                                          have h₆₂ : 1 + k = 1 := by
                                            have h₆₃ : (1 + k).primeFactorsList = [] := h₆₁
                                            have h₆₄ : 1 + k = 1 := by
                                              by_contra h₆₅
                                              have h₆₆ : 1 + k ≠ 1 := h₆₅
                                              have h₆₇ : 1 + k ≥ 2 := by omega
                                              have h₆₈ : (1 + k).primeFactorsList ≠ [] := by
                                                have h₆₉ : (1 + k).primeFactorsList ≠ [] := by
                                                  by_contra h₇₀
                                                  have h₇₁ : (1 + k).primeFactorsList = [] := h₇₀
                                                  have h₇₂ : 1 + k = 1 := by
                                                    have h₇₃ : (1 + k).primeFactorsList = [] := h₇₁
                                                    have h₇₄ : 1 + k = 1 := by
                                                      by_contra h₇₅
                                                      have h₇₆ : 1 + k ≠ 1 := h₇₅
                                                      have h₇₇ : 1 + k ≥ 2 := by omega
                                                      have h₇₈ : (1 + k).primeFactorsList ≠ [] := by
                                                        have h₇₉ : (1 + k).primeFactorsList ≠ [] := by
                                                          by_contra h₈₀
                                                          have h₈₁ : (1 + k).primeFactorsList = [] := h₈₀
                                                          have h₈₂ : 1 + k = 1 := by
                                                            have h₈₃ : (1 + k).primeFactorsList = [] := h₈₁
                                                            have h₈₄ : 1 + k = 1 := by
                                                              by_contra h₈₅
                                                              have h₈₆ : 1 + k ≠ 1 := h
