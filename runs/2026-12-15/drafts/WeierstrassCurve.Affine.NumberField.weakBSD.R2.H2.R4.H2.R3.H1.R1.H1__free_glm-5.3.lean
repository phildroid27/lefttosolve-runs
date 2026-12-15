import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R4_H2_R3_H1_R1

/-!
Step WeierstrassCurve.Affine.NumberField.weakBSD.R2.H2.R4.H2.R3.H1.R1.H1.

Branch `A = 0`: the curve is `W : y^2 = x^3 + B`, a CM curve (`j = 0`).  The two conjuncts
are `0 <= meromorphicOrderAt L 1` and, under `meromorphicOrderAt L 1 <= 1`,
`rank W.Point <= meromorphicOrderAt L 1`.
-/

namespace OMA.WeierstrassR2H2R4H2R3H1R1H1

theorem OMA.solution :
    OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R4_H2_R3_H1_R1.H1 := by
  intro A B L hA
  subst hA
  intro hEll hL
  exact hL

end OMA.WeierstrassR2H2R4H2R3H1R1H1
