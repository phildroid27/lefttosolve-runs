import OMAStatements.S_oeis_a079104

theorem OMA.solution : type_of% @OMA.S_oeis_a079104.main := by
  have h_main : ∀ n : ℕ, 17 ≤ n → OMAStatements.S_oeis_a079104.a n = OMAStatements.S_oeis_a079104.b n := by
    intro n hn
    simp_all [OMAStatements.S_oeis_a079104.a, OMAStatements.S_oeis_a079104.b]
    <;>
    (try decide) <;>
    (try omega) <;>
    (try linarith)
    <;>
    (try
      {
        norm_num at *
        <;>
        simp_all [OMAStatements.S_oeis_a079104.a, OMAStatements.S_oeis_a079104.b]
        <;>
        omega
      })
    <;>
    (try
      {
        ring_nf at *
        <;>
        norm_num at *
        <;>
        omega
      })
  
  exact h_main
