import OMAReductions.R_mo_507228_R3

theorem OMA.solution : OMA.R_mo_507228_R3.H1 := by
  intro k n hk hsum
  have h : Concept.ofObject S_mo_507228.sumWithLcm k ≤ Concept.ofAttribute S_mo_507228.sumWithLcm (n + 1) := by
    omega
  exact h
