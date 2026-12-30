import OMAReductions.R_wpc_omega_equals_two_R1

open OMA.R_wpc_omega_equals_two_R1 MvPolynomial OMA.S_wpc_omega_equals_two

theorem OMA.solution : OMA.R_wpc_omega_equals_two_R1.H1 := by
  intro F hF
  by_contra h
  have h₁ : Finite F := by
    -- A field of characteristic zero is infinite, so this case cannot occur.
    have h₂ : ¬Finite F := not_finite F
    exfalso
    exact h₂ h
  -- Derive a contradiction from F being finite and of characteristic zero.
  have h₂ : ¬Finite F := not_finite F
  exact h₂ h₁
