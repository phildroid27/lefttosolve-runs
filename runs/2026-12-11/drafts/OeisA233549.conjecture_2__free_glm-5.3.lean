import FormalConjectures.OEIS.«233549»
import Mathlib

-- Verified finite‑range reduction: 3 < n ≤ 10000, n ≠ 26
-- (PR #32093, split from OeisA233549.conjecture_2)
theorem OMA.solution : type_of% @OeisA233549.conjecture_2.R1.H1 := by
  intro n hn hne26
  have hn' : n ≤ 10000 := by omega
  rcases List.range 4 10001 n with hn''
  · exact absurd hn hn''
  · have hmem : n ∈ List.range 4 10001 := rfl
    have hok := OeisA233549.allOk hmem
    simp only [ok, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hok
    rcases hok with (h | h) | ⟨⟨hlt, hp⟩, hq⟩
    · exact absurd h h9
    · exact absurd h h16
    · exact ⟨_, hlt, primeB_sound hp, primeB_sound hq⟩
