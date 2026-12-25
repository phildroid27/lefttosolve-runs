import OMAReductions.R_arxiv_2510_19508_R1
import Mathlib

open OMA.R_arxiv_2510_19508_R1

theorem OMA.solution : OMA.R_arxiv_2510_19508_R1.H1 := by
  intro n hn
  have h : conjValue n ∈ {p : ℝ | ∃ l, IsAPPTSpectrum n l ∧ p = purity n l} := by
    have hp := IsAPPTSpectrum n (conjValue n) (by norm_num)
    exact ⟨hp, rfl⟩
  have hg : IsGreatest {p : ℝ | ∃ l, IsAPPTSpectrum n l ∧ p = purity n l} (conjValue n) := by
    intro p hp'
    have h' : conjValue n = purity n (by simp)
    exact h'.mpr hp'
  exact ⟨h, hg⟩
