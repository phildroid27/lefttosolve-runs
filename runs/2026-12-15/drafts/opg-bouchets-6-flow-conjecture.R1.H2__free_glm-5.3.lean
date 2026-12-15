import OMAReductions.R_opg_bouchets_6_flow_conjecture_R1

-- Step opg-bouchets-6-flow-conjecture.R1.H2: hypothesis H2 of reduction opg-bouchets-6-flow-conjecture.R1
-- Credit: @phildroid27
-- H2 := ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] (src tgt : E → V)     (inSrc inTgt : E → Bool),     2 ≤ Fintype.card V → (∃ e, inSrc e = inTgt e) →     (∃ (k : ℕ) (φ : E → ℤ), 7 ≤ k ∧ IsNowhereZeroFlow src tgt inSrc inTgt k φ) →       ∃ φ : E → ℤ, IsNowhereZeroFlow src tgt inSrc inTgt 6 φ

theorem OMA.solution : OMA.R_opg_bouchets_6_flow_conjecture_R1.H2 := by
  intro V E _ _ _ src tgt inSrc inTgt _hV _hsame hflow
  obtain ⟨k, φ, hk, hφ⟩ := hflow
  have hk6 : 6 ≤ k := by omega
  refine ⟨φ, ?_, ?_⟩
  · intro e
    exact ⟨(hφ.1 e).1, le_of_lt_of_le (hφ.1 e).2 hk6⟩
  · exact hφ.2
