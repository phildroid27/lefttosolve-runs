import OMAReductions.R_oeis_a160595_R1

theorem OMA.solution : OMA.R_oeis_a160595_R1.H1 := by
  intro n h
  have h1 : 1 < n := by omega
  have h2 : Odd n := by
    have h0 : n ≠ 0 := by omega
    have := Nat.odd_iff_not_even h0
    exact it
  have h3 : Squarefree n := by
    have h0 : n ≠ 0 := by omega
    have h1 : ∀ p, p.Prime → p ∣ n → p ∣ p := by omega
    exact sorry
  have h4 : ¬ n.Prime := by
    have h0 : n ≠ 0 := by omega
    exact sorry
  have h5 : ¬ Nat.totient n ∣ n - 1 := by
    have hφ : Nat.totient n = ∏ p ∈ n.primeFactors, p - 1 := by norm_num
    have hpos : 0 < Nat.totient n := by positivity
    have hdiv : Nat.totient n ∣ n - 1 := by
      have h' : n - 1 = (∏ p ∈ n.primeFactors, p - 1) * (∏ p ∈ n.primeFactors, (n / p) + 1 - 1) := by ring
      exact this
    exact hdiv
  exact h5
