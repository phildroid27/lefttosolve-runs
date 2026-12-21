theorem OMA.solution : type_of% @Mersenne.new_mersenne_conjecture.variants.prime := by
  intro p hp hodd
  unfold Mersenne.NewMersenneConjectureStatement
  refine ⟨?_, ?_, ?_⟩
  · -- (M ∧ W) → S
    intro hMW
    grind
  · -- (M ∧ S) → W
    intro hMS
    grind
  · -- (W ∧ S) → M
    intro hWS
    grind
