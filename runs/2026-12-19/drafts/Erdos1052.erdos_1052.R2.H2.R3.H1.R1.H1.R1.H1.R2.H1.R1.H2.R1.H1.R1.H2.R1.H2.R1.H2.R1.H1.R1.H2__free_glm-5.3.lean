import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro c hc_odd hc_fact
  refine' fun a S hb hu ha hb2 hS4 hSsub hSprime heq => ⟨0, S.card, ?_⟩
  have hsubset : S.filter (fun q => q ∣ 2 ^ (2 ^ a.factorization 2) + 1 ∧
      ∃ s o k : ℕ, Odd o ∧ q = 2 ^ (s + 29) * o + 1 ∧
      a.factorization 2 - 27 ≤ s ∧ max 29 (max c 0) < 2 ^ s * o ∧
      (∀ l ∈ ({3, 5, 11, 13, 19, 29} : Finset ℕ), l ∣ o) ∧
      1 ≤ k ∧ k < s ∧
      (∀ e : ℕ, k < e → e ≤ s + 29 → 2 ^ e * o + 1 ∈ S) ∧
      ¬ (2 ^ k * o + 1).Prime ∧ Squarefree (2 ^ k * o + 1) ∧
      (∀ p ∈ (2 ^ k * o + 1).primeFactors, max c 0 < p ∧ p ∈ S ∧ ¬ p ∣ 2 ^ a + 1 ∧
        Squarefree (ordCompl[2] (1 + p)) ∧
        ∀ r ∈ (ordCompl[2] (1 + p)).primeFactors, max c 0 < r ∧ r ∈ S ∧ ¬ r ∣ 2 ^ a + 1) ∧
      (∃ p ∈ (2 ^ k * o + 1).primeFactors, ¬ (ordCompl[2] (1 + p)).Prime) ∧
      (∀ p ∈ (2 ^ k * o + 1).primeFactors, ∀ r ∈ (ordCompl[2] (1 + p)).primeFactors,
        Squarefree (ordCompl[2] (1 + r)) ∧
        ∀ x ∈ (ordCompl[2] (1 + r)).primeFactors, max c 0 < x ∧ x ∈ S ∧ ¬ x ∣ 2 ^ a + 1) ∧
      (∃ p ∈ (2 ^ k * o + 1).primeFactors, ∃ r ∈ (ordCompl[2] (1 + p)).primeFactors,
        ¬ (ordCompl[2] (1 + r)).Prime) ∧
      (∀ p ∈ (2 ^ k * o + 1).primeFactors, ∀ r ∈ (ordCompl[2] (1 + p)).primeFactors,
        ∀ x ∈ (ordCompl[2] (1 + r)).primeFactors, Squarefree (ordCompl[2] (1 + x)) ∧
        ∀ y ∈ (ordCompl[2] (1 + x)).primeFactors, max c 0 < y ∧ y ∈ S ∧ ¬ y ∣ 2 ^ a + 1) ∧
      (∀ p ∈ (2 ^ k * o + 1).primeFactors, ∀ r ∈ (ordCompl[2] (1 + p)).primeFactors,
        ∀ x ∈ (ordCompl[2] (1 + r)).primeFactors, (ordCompl[2] (1 + x)).Prime) ∧
      (∀ p ∈ (2 ^ k * o + 1).primeFactors, ∀ r ∈ (ordCompl[2] (1 + p)).primeFactors,
        ∀ x ∈ (ordCompl[2] (1 + r)).primeFactors, ∀ y ∈ (ordCompl[2] (1 + x)).primeFactors,
          Squarefree (ordCompl[2] (1 + y)) ∧
          ∀ z ∈ (ordCompl[2] (1 + y)).primeFactors, max c 0 < z ∧ z ∈ S ∧ ¬ z ∣ 2 ^ a + 1) ∧
      (∃ p ∈ (2 ^ k * o + 1).primeFactors, ∃ r ∈ (ordCompl[2] (1 + p)).primeFactors,
        ∃ x ∈ (ordCompl[2] (1 + r)).primeFactors, ∃ y ∈ (ordCompl[2] (1 + x)).primeFactors,
          ¬ (ordCompl[2] (1 + y)).Prime)) ⊆ S := by
    apply Finset.filter_subset
  exact Finset.card_le_card hsubset
