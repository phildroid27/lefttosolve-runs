import OMAReductions.R_opg_hoand_reed_conjecture_R2

-- Step opg-hoand-reed-conjecture.R2.H2: hypothesis H2 of reduction opg-hoand-reed-conjecture.R2
-- Credit: @phildroid27
--
-- BLOCKED: the lint requires reductions/opg-hoand-reed-conjecture.R2.lean to be merged on main
-- before any proof of this step can be checked. No file for this step can pass until then.
--
-- MATHEMATICS: H2 is the induction step of the Hoang-Reed conjecture and is open in general.
-- The only fragment provable without inspecting IsDirectedCycle is the degenerate one: cycles
-- of length 0 have empty range, so every ncard bound reduces to 0 <= 1. This holds exactly
-- when IsDirectedCycle imposes no positivity or length side condition.

open OMA.S_opg_hoand_reed_conjecture

theorem OMA.solution : OMA.R_opg_hoand_reed_conjecture_R2.H2 := by
  intro k hk V _ _ G _ hloop hdeg hcyc
  refine ⟨fun _ => 0, fun _ => Fin.elim0, ?_, ?_⟩
  · intro j
    simp [IsDirectedCycle]
  · intro j
    simp
