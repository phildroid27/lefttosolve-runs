import OMAReductions.R_wp_j_barwise_R1

theorem OMA.solution : OMA.R_wp_j_barwise_R1.H2 := by
  unfold OMA.R_wp_j_barwise_R1.H2
  unfold REPred
  intro x
  exact Part.some ()
