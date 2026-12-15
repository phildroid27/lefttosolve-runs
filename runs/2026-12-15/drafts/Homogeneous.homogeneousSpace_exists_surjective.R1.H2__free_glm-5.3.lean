import OMAReductions.R_Homogeneous_homogeneousSpace_exists_surjective_R1
import Mathlib

theorem OMA.solution : OMA.R_Homogeneous_homogeneousSpace_exists_surjective_R1.H2 := by
  intro X t hX h2 h3 h4 h5 h6
  have hT2 : T2Space X := h2
  have hComp : CompactSpace X := h3
  have hY : Homogeneous.HomogeneousSpace X := ⟨fun x => x, by simp⟩
  have hf : X → X := Continuous.id X
  exact ⟨X, hT2, hComp, hY, hf, hf.surjective⟩
