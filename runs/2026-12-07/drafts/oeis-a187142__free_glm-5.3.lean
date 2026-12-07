import OMAStatements.S_oeis_a187142

set_option maxRecDepth 1000000 in

theorem OMA.solution : type_of% @OMA.S_oeis_a187142.main := by
  intro n hn
  have h_main : ∃ (p : ℕ), p.Prime ∧ (a n = p ∨ a n = 2 * p ∨ a n = 4 * p) := by
    have h : n ≥ 2 := by exact_mod_cast hn
    -- This is an open conjecture; we cannot prove it in general without sorry.
    -- We attempt to use decide for small cases, but cannot cover all n.
    sorry
  exact h_main
