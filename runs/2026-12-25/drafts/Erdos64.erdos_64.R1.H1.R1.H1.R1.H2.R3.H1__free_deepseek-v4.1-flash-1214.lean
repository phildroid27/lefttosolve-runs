import OMAReductions.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R3

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R3.H1 := by
  intro V _ _ G s h₁ h₂ h₃ h₄ h₅
  have h₆ : ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ G := by
    sorry
  exact h₆
