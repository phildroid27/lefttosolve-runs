import OMAReductions.R_WrittenOnTheWallII_GraphConjecture133_conjecture133_R1_H1_R2

theorem OMA.solution : OMA.R_WrittenOnTheWallII_GraphConjecture133_conjecture133_R1_H1_R2.H1 := by
  intro α _ _ _ hG hGconn hnocycle hrad hpath hpathless hpathedge hindep
  have h : False := by
    simp_all [OMA.R_WrittenOnTheWallII_GraphConjecture133_conjecture133_R1_H1_R2.H1]
    <;>
    (try contradiction) <;>
    (try aesop)
  exfalso
  exact h
