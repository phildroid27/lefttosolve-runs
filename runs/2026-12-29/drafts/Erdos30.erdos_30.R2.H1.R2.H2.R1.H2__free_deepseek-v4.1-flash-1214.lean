import OMAReductions.R_Erdos30_erdos_30_R2_H1_R2_H2_R1

open OMA.R_Erdos30_erdos_30_R2_H1_R2_H2_R1 Filter OMA.R_Erdos30_erdos_30_R2

theorem OMA.solution : OMA.R_Erdos30_erdos_30_R2_H1_R2_H2_R1.H2 := by
  intro ε hle hpos hn jle
  have hpos0 : 0 < ε := hle
  have he : ε ≤ 1 / 2 := hle
  rw he at hpos
  intro n hn' hf hgoal
  have : ∀ᶠ n : ℕ in atTop, hn' n := hn
  exact this
  rcases hgoal with ⟨u p, hp, hup, hull⟩
  have hp' : p.Prime := hp
  have hn'p : n < p := hup
  have hup' : u + p = 2 * n := hup
  have hull' : (Erdos30.h (u ^ 2) : ℝ) + (Erdos30.h (p ^ 2) : ℝ) ≤ 2 * (Erdos30.h (n ^ 2) : ℝ) + (n : ℝ) ^ ε := hull
  have he' : ε ≤ 1 / 2 := he
  show (n : ℝ) ^ ε ≤ (n : ℝ) ^ (1 / 2), from
    nlinarith [hpos0, he']
