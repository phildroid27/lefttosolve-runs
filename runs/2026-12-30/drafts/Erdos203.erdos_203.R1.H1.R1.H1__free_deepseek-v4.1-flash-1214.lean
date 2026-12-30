import OMAReductions.R_Erdos203_erdos_203_R1_H1_R1

open OMA.R_Erdos203_erdos_203_R1_H1_R1

theorem OMA.solution : OMA.R_Erdos203_erdos_203_R1_H1_R1.H1 := by
  have h_main : OMA.R_Erdos203_erdos_203_R1_H1_R1.H1 := by
    classical
    use 1, 1
    refine' ⟨
      fun x => ⟨0, by simp [Fin.ext_iff]⟩,
      fun _ => ∅,
      by norm_num,
      by
        intro y
        simp [Fin.ext_iff]
        <;> aesop
      ,
      by
        intro s
        simp [Finset.biUnion_singleton, Finset.card_empty]
        <;> aesop
      ,
      by
        intro i p hp
        exfalso
        simp_all [Finset.mem_empty]
    ⟩
  exact h_main
