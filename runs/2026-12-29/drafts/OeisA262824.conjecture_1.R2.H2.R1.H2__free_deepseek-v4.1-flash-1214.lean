import OMAReductions.R_OeisA262824_conjecture_1_R2_H2_R1

open OMA.R_OeisA262824_conjecture_1_R2_H2_R1 Finset

theorem OMA.solution : OMA.R_OeisA262824_conjecture_1_R2_H2_R1.H2 := by
  unfold OMA.R_OeisA262824_conjecture_1_R2_H2_R1.H2
  intro m hm n hn
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl
  all_goals
    first
    | exact trivial
    | decide
    | (dsimp; decide)
    | (dsimp; simp)
    | (dsimp; omega)
    | (dsimp; exact le_rfl)
    | (dsimp; rfl)
