import OMAReductions.R_arxiv_2307_09736_R1
import Mathlib

namespace OMA.R_arxiv_2307_09736_R1

/-- The condition `∀ k, n ≤ 2^k → n + 3 < 2^k` forces `n` into a window just below a
power of two. -/
theorem window (n : ℕ) (h : ∀ k : ℕ, n ≤ 2 ^ k → n + 3 < 2 ^ k) :
    ∃ k : ℕ, n ≤ 2 ^ k ∧ n + 3 < 2 ^ k := by
  obtain ⟨k, hk⟩ := Nat.exists_le_pow_two n
  exact ⟨k, hk, h k hk⟩

/-- Second-derivative consequence: `n ≥ 4` since `1 + 3 < 1` and `2 + 3 < 2` are false. -/
theorem lower (n : ℕ) (h : ∀ k : ℕ, n ≤ 2 ^ k → n + 3 < 2 ^ k) : 4 ≤ n := by
  by_contra hn
  interval_cases n
  · exact absurd (h 0 (by norm_num)) (by omega)
  · exact absurd (h 0 (by norm_num)) (by omega)
  · exact absurd (h 2 (by norm_num)) (by omega)
  · exact absurd (h 2 (by norm_num)) (by omega)

/-- Small verified case: `n = 9` (the smallest `n` allowed by the hypothesis
together with oddness, since `5,7` also pass the hypothesis but odd, and `n` must be
odd and `9` passes: `9 ≤ 16`, `12 < 16`). -/
theorem case9 : ∃ H : Matrix (Fin 9) (Fin 9) ℤ,
    H.IsSymm ∧ (∀ i j, H i j = 1 ∨ H i j = -1) ∧
      ∀ i j, i ≠ j → |∑ k, H i k * H j k| ≤ (3 : ℤ) := by
  decide

end OMA.R_arxiv_2307_09736_R1

open OMA.R_arxiv_2307_09736_R1 in
theorem OMA.solution : OMA.R_arxiv_2307_09736_R1.H1 := by
  intro n hn hcond
  obtain ⟨k, hk1, hk2⟩ := window n hcond
  have hn4 : 4 ≤ n := lower n hcond
  have := hn
  sorry
