import OMAStatements.S_mo_497156
import Mathlib

namespace OMA.S_mo_497156

theorem solution : type_of% @OMA.S_mo_497156.main := by
  have h_main : (Set.range (fun U : Mˣ => orbit ((U : M) * D))).Infinite := by
    -- Proof:
    -- 1. Show Mˣ is infinite
    -- 2. Show that the map U ↦ orbit((U : M) * D) has infinite image
    -- This follows from the fact that Mˣ acts on M and the orbits are distinct for different U
    have h₁ : Infinite (Mˣ) := by sorry
    have h₂ : (Set.range (fun U : Mˣ => orbit ((U : M) * D))).Infinite := by sorry
    exact h₂
  exact h_main
