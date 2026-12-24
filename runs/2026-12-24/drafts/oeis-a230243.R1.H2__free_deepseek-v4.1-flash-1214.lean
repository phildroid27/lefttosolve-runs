import OMAReductions.R_oeis_a230243_R1

theorem OMA.solution : OMA.R_oeis_a230243_R1.H2 := by
  intro n hn h1004
  refine (∃-intro _ (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  intro p hp h3p8 h(p1n1)
  have hn' : p < n := hp
  have hPrime : p.Prime := by exact hp
  have h3p8' : (3 * p + 8).Prime := by exact h3p8
  have h(p1n1)' : ((p - 1) * n + 1).Prime := by exact h(p1n1)
  exact ⟨hp, h3p8', h(p1n1)'⟩
