theorem OMA.solution : OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_R1.H1 := by
  intro V _ _ G _ hcub hcol
  obtain ⟨c⟩ := hcol
  refine ⟨fun i => cls c ⟨i.val % 3, Nat.mod_lt _ (by norm_num)⟩, fun i => cls_perfect hcub c _,
    fun e he => ?_⟩
  simp only [mem_cls he]
  generalize c ⟨e, he⟩ = j
  fin_cases j <;> decide
