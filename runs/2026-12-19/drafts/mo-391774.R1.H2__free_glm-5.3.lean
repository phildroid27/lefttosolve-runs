import OMAReductions.R_mo_391774_R1

-- Step mo-391774.R1.H2: hypothesis H2 of reduction mo-391774.R1
-- Credit: @phildroid27
-- H2 := boundedDiophantine {n : ℤ | 0 ≤ n}

theorem OMA.solution : OMA.R_mo_391774_R1.H2 := by
  unfold OMA.R_mo_391774_R1.H2
  refine ⟨1, ?_⟩
  intro n
  constructor
  · rintro ⟨m, hm⟩
    exact hm
  · intro hn
    refine ⟨hn, rfl⟩
