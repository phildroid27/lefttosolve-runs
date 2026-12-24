import OMAReductions.R_oeis_a348846_R1
import Mathlib

open OMA.R_oeis_a348846_R1 in
theorem OMA.solution : OMA.R_oeis_a348846_R1.H1 := by
  intro p hp hodd n hn hlt
  have hp2 : 2 ≤ p := hp.two_le
  have hp3 : 3 ≤ p := by
    rcases hp.eq_two_or_odd with h | h
    · subst h
      exact absurd hodd (by decide)
    · omega
  have hpn : p ∣ n := by
    have hn2 : 2 ≤ n := by
      have : 2 ≤ p ^ 3 := by nlinarith
      omega
    exact greatestPrimeFactor_dvd hn2 hn
  have h2p : 2 * p < n := by
    have h1 : 2 * p ≤ p ^ 3 := by nlinarith
    omega
  refine ⟨2 * p, h2p, by omega, ?_⟩
  dsimp only
  refine ⟨?_, ?_
