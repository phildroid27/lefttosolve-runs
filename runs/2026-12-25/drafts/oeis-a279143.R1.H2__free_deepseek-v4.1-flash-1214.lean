import OMAReductions.R_oeis_a279143_R1

theorem OMA.solution : OMA.R_oeis_a279143_R1.H2 := by
  intro t x h1 h2 h3 h4 h5
  rcases h5 with (h5a | h5a | h5a)
  rcases h4 with ⟨h4a, h4b⟩
  have h6 : x % 8 = 3 ∨ (x + 8 * ↑t + 1) % 24 = 2 ∨ (x + 8 * ↑t + 1) % 24 = 22 := h5a
  have h7 : t % 2 = 1 := h4b
  have h8 : 24 ≤ t := h1
  have h9 : 3 ≤ x := h2
  have h10 : x + 15 ≤ ↑t := h3
  have h11 : x + 15 ≤ t := eq_of_lt _ _ _ h10
  have h12 : cell 137 t x 1 = true := by
    have h13 : x + 15 ≤ t := eq_of_lt _ _ _ h10
    have h14 : t % 2 = 1 := h4b
    have h15 : x % 8 = 3 ∨ (x + 8 * t + 1) % 24 = 2 ∨ (x + 8 * t + 1) % 24 = 22 := h5a
    exact this
