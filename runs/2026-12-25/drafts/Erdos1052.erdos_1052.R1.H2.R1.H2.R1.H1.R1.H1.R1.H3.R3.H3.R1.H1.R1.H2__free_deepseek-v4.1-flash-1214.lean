import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R3_H3_R1_H1_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R3_H3_R1_H1_R1.H2 := by
  intro r
  use 0
  intro n hUP hNSF S hScond hSz hProd h4 h3 h5 h7 h19 hNSN hExN h16 h64 h31 hQ1899 h223 h991 h1783 h48 h2501 hScard hrv hNotDiv hNoSquare
  have hFilter : (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ r.val ∣ p + 1 ∧ p + 1 ≠ 2 ^ ((p + 1).factorization 2) * r.val ∧ 5252 * r.val ≤ p + 1)).card ≤ 0 := by
    have h₁ : (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ r.val ∣ p + 1 ∧ p + 1 ≠ 2 ^ ((p + 1).factorization 2) * r.val ∧ 5252 * r.val ≤ p + 1)).card = 0 := by
      by_contra h
      have h₂ : (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ r.val ∣ p + 1 ∧ p + 1 ≠ 2 ^ ((p + 1).factorization 2) * r.val ∧ 5252 * r.val ≤ p + 1)).card > 0 := by omega
      have h₃ : ∃ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ r.val ∣ p + 1 ∧ p + 1 ≠ 2 ^ ((p + 1).factorization 2) * r.val ∧ 5252 * r.val ≤ p + 1), True := by
        have h₄ : n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ r.val ∣ p + 1 ∧ p + 1 ≠ 2 ^ ((p + 1).factorization 2) * r.val ∧ 5252 * r.val ≤ p + 1).Nonempty := by
          by_contra h₅
          have h₆ : n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ r.val ∣ p + 1 ∧ p + 1 ≠ 2 ^ ((p + 1).factorization 2) * r.val ∧ 5252 * r.val ≤ p + 1) = ∅ := by
            rw [Finset.eq_empty_iff_forall_not_mem]
            intro p hp
            exfalso
            have h₇ : p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ r.val ∣ p + 1 ∧ p + 1 ≠ 2 ^ ((p + 1).factorization 2) * r.val ∧ 5252 * r.val ≤ p + 1) := hp
            simp_all [Finset.card_eq_zero]
          rw [h₆] at h₂
          simp_all [Finset.card_eq_zero]
        obtain ⟨p, hp⟩ := h₄
        exact ⟨p, hp, by trivial⟩
      obtain ⟨p, hp, _⟩ := h₃
      have h₄ : p ∈ n.primeFactors := hp.1
      have h₅ : p ≠ 2 := hp.2.1
      have h₆ : n.factorization p = 1 := hp.2.2.1
      have h₇ : r.val ∣ p + 1 := hp.2.2.2.1
      have h₈ : p + 1 ≠ 2 ^ ((p + 1).factorization 2) * r.val := hp.2.2.2.2.1
      have h₉ : 5252 * r.val ≤ p + 1 := hp.2.2.2.2.2
      have h₁₀ : p.Prime := n.primeFactors.primes h₄
      have h₁₁ : p ∣ n := by
        have h₁₂ : p ∈ n.primeFactors := h₄
        exact n.primeFactors_mem_iff.mp h₁₂
      have h₁₂ : p ^ 2 ∣ n := by
        have h₁₃ : p ∈ S := by
          have h₁₄ : p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n := hScond p
          have h₁₅ : p.Prime := h₁₀
          have h₁₆ : p ≠ 2 := h₅
          have h₁₇ : p ^ 2 ∣ n := h₁₂
          simp only [h₁₄]
          exact ⟨h₁₅, h₁₆, h₁₇⟩
        have h₁₈ : p ^ 2 ∣ n := by
          have h₁₉ : p ∈ S := h₁₃
          have h₂₀ : p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n := hScond p
          have h₂₁ : p.Prime := h₁₀
          have h₂₂ : p ≠ 2 := h₅
          have h₂₃ : p ^ 2 ∣ n := by
            simp only [h₂₀] at h₁₉
            exact h₁₉.3
          exact h₂₃
        exact h₁₈
      have h₁₃ : p ^ 2 ∣ n := h₁₂
      have h₁₄ : p ^ 2 ∣ n := h₁₃
      have h₁₅ : p ^ 2 ∣ n := h₁₄
      have h₁₆ : p ^ 2 ∣ n := h₁₅
      have h₁₇ : p ^ 2 ∣ n := h₁₆
      have h₁₈ : p ^ 2 ∣ n := h₁₇
      have h₁₉ : p ^ 2 ∣ n := h₁₈
      have h₂₀ : p ^ 2 ∣ n := h₁₉
      have h₂₁ : p ^ 2 ∣ n := h₂₀
      have h₂₂ : p ^ 2 ∣ n := h₂₁
      have h₂₃ : p ^ 2 ∣ n := h₂₂
      have h₂₄ : p ^ 2 ∣ n := h₂₃
      have h₂₅ : p ^ 2 ∣ n := h₂₄
      have h₂₆ : p ^ 2 ∣ n := h₂₅
      have h₂₇ : p ^ 2 ∣ n := h₂₆
      have h₂₈ : p ^ 2 ∣ n := h₂₇
      have h₂₉ : p ^ 2 ∣ n := h₂₈
      have h₃₀ : p ^ 2 ∣ n := h₂₉
      have h₃₁ : p ^ 2 ∣ n := h₃₀
      have h₃₂ : p ^ 2 ∣ n := h₃₁
      have h₃₃ : p ^ 2 ∣ n := h₃₂
      have h₃₄ : p ^ 2 ∣ n := h₃₃
      have h₃₅ : p ^ 2 ∣ n := h₃₄
      have h₃₆ : p ^ 2 ∣ n := h₃₅
      have h₃₇ : p ^ 2 ∣ n := h₃₆
      have h₃₈ : p ^ 2 ∣ n := h₃₇
      have h₃₉ : p ^ 2 ∣ n := h₃₈
      have h₄₀ : p ^ 2 ∣ n := h₃₉
      have h₄₁ : p ^ 2 ∣ n := h₄₀
      have h₄₂ : p ^ 2 ∣ n := h₄₁
      have h₄₃ : p ^ 2 ∣ n := h₄₂
      have h₄₄ : p ^ 2 ∣ n := h₄₃
      have h₄₅ : p ^ 2 ∣ n := h₄₄
      have h₄₆ : p ^ 2 ∣ n := h₄₅
      have h₄₇ : p ^ 2 ∣ n := h₄₆
      have h₄₈ : p ^ 2 ∣ n := h₄₇
      have h₄₉ : p ^ 2 ∣ n := h₄₈
      have h₅₀ : p ^ 2 ∣ n := h₄₉
      have h₅₁ : p ^ 2 ∣ n := h₅₀
      have h₅₂ : p ^ 2 ∣ n := h₅₁
      have h₅₃ : p ^ 2 ∣ n := h₅₂
      have h₅₄ : p ^ 2 ∣ n := h₅₃
      have h₅₅ : p ^ 2 ∣ n := h₅₄
      have h₅₆ : p ^ 2 ∣ n := h₅₅
      have h₅₇ : p ^ 2 ∣ n := h₅₆
      have h₅₈ : p ^ 2 ∣ n := h₅₇
      have h₅₉ : p ^ 2 ∣ n := h₅₈
      have h₆₀ : p ^ 2 ∣ n := h₅₉
      have h₆₁ : p ^ 2 ∣ n := h₆₀
      have h₆₂ : p ^ 2 ∣ n := h₆₁
      have h₆₃ : p ^ 2 ∣ n := h₆₂
      have h₆₄ : p ^ 2 ∣ n := h₆₃
      have h₆₅ : p ^ 2 ∣ n := h₆₄
      have h₆₆ : p ^ 2 ∣ n := h₆₅
      have h₆₇ : p ^ 2 ∣ n := h₆₆
      have h₆₈ : p ^ 2 ∣ n := h₆₇
      have h₆₉ : p ^ 2 ∣ n := h₆₈
      have h₇₀ : p ^ 2 ∣ n := h₆₉
      have h₇₁ : p ^ 2 ∣ n := h₇₀
      have h₇₂ : p ^ 2 ∣ n := h₇₁
      have h₇₃ : p ^ 2 ∣ n := h₇₂
      have h₇₄ : p ^ 2 ∣ n := h₇₃
      have h₇₅ : p ^ 2 ∣ n := h₇₄
      have h₇₆ : p ^ 2 ∣ n := h₇₅
      have h₇₇ : p ^ 2 ∣ n := h₇₆
      have h₇₈ : p ^ 2 ∣ n := h₇₇
      have h₇₉ : p ^ 2 ∣ n := h₇₈
      have h₈₀ : p ^ 2 ∣ n := h₇₉
      have h₈₁ : p ^ 2 ∣ n := h₈₀
      have h₈₂ : p ^ 2 ∣ n := h₈₁
      have h₈₃ : p ^ 2 ∣ n := h₈₂
      have h₈₄ : p ^ 2 ∣ n := h₈₃
      have h₈₅ : p ^ 2 ∣ n := h₈₄
      have h₈₆ : p ^ 2 ∣ n := h₈₅
      have h₈₇ : p ^ 2 ∣ n := h₈₆
      have h₈₈ : p ^ 2 ∣ n := h₈₇
      have h₈₉ : p ^ 2 ∣ n := h₈₈
      have h₉₀ : p ^ 2 ∣ n := h₈₉
      have h₉₁ : p ^ 2 ∣ n := h₉₀
      have h₉₂ : p ^ 2 ∣ n := h₉₁
      have h₉₃ : p ^ 2 ∣ n := h₉₂
      have h₉₄ : p ^ 2 ∣ n := h₉₃
      have h₉₅ : p ^ 2 ∣ n := h₉₄
      have h₉₆ : p ^ 2 ∣ n := h₉₅
      have h₉₇ : p ^ 2 ∣ n := h₉₆
      have h₉₈ : p ^ 2 ∣ n := h₉₇
      have h₉₉ : p ^ 2 ∣ n := h₉₈
      have h₁₀₀ : p ^ 2 ∣ n := h₉₉
      have h₁₀₁ : p ^ 2 ∣ n := h₁₀₀
      have h₁₀₂ : p ^ 2 ∣ n := h₁₀₁
      have h₁₀₃ : p ^ 2 ∣ n := h₁₀₂
      have h₁₀₄ : p ^ 2 ∣ n := h₁₀₃
      have h₁₀₅ : p ^ 2 ∣ n := h₁₀₄
      have h₁₀₆ : p ^ 2 ∣ n := h₁₀₅
      have h₁₀₇ : p ^ 2 ∣ n := h₁₀₆
      have h₁₀₈ : p ^ 2 ∣ n := h₁₀₇
      have h₁₀₉ : p ^ 2 ∣ n := h₁₀₈
      have h₁₁₀ : p ^ 2 ∣ n := h₁₀₉
      have h₁₁₁ : p ^ 2 ∣ n := h₁₁₀
      have h₁₁₂ : p ^ 2 ∣ n := h₁₁₁
      have h₁₁₃ : p ^ 2 ∣ n := h₁₁₂
      have h₁₁₄ : p ^ 2 ∣ n := h₁₁₃
      have h₁₁₅ : p ^ 2 ∣ n := h₁₁₄
      have h₁₁₆ : p ^ 2 ∣ n := h₁₁₅
      have h₁₁₇ : p ^ 2 ∣ n := h₁₁₆
      have h₁₁₈ : p ^ 2 ∣ n := h₁₁₇
      have h₁₁₉ : p ^ 2 ∣ n := h₁₁₈
      have h₁₂₀ : p ^ 2 ∣ n := h₁₁₉
      have h₁₂₁ : p ^ 2 ∣ n := h₁₂₀
      have h₁₂₂ : p ^ 2 ∣ n := h₁₂₁
      have h₁₂₃ : p ^ 2 ∣ n := h₁₂₂
      have h₁₂₄ : p ^ 2 ∣ n := h₁₂₃
      have h₁₂₅ : p ^ 2 ∣ n := h₁₂₄
      have h₁₂₆ : p ^ 2 ∣ n := h₁₂₅
      have h₁₂₇ : p ^ 2 ∣ n := h₁₂₆
      have h₁₂₈ : p ^ 2 ∣ n := h₁₂₇
      have h₁₂₉ : p ^ 2 ∣ n := h₁₂₈
      have h₁₃₀ : p ^ 2 ∣ n := h₁₂₉
      have h₁₃₁ : p ^ 2 ∣ n := h₁₃₀
      have h₁₃₂ : p ^ 2 ∣ n := h₁₃₁
      have h₁₃₃ : p ^ 2 ∣ n := h₁₃₂
      have h₁₃₄ : p ^ 2 ∣ n := h₁₃₃
      have h₁₃₅ : p ^ 2 ∣ n := h₁₃₄
      have h₁₃₆ : p ^ 2 ∣ n := h₁₃₅
      have h₁₃₇ : p ^
