import OMAReductions.R_mo_217529_R1

theorem OMA.solution : OMA.R_mo_217529_R1.H2 := by
  intro B _ M h i u v hu hru hrv
  refine Function.ne_update_self_iff.mp ?_
  -- Remaining subgoals:
  -- ⊢ DecidableEq (List (B × Bool))
  -- ⊢ S_mo_217529.wordValue M ≠
  Function.update (S_mo_217529.wordValue M) ((i, true) :: u) (S_mo_217529.wordValue M ((i, false) :: v))
