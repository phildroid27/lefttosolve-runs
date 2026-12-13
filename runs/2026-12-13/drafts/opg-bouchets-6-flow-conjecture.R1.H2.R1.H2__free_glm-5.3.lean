import OMAReductions.R_opg_bouchets_6_flow_conjecture_R1_H2_R1

-- Step opg-bouchets-6-flow-conjecture.R1.H2.R1.H2
-- Credit: @phildroid27

namespace OMAFlowStep

/-- From a nowhere-zero `k`-flow with `k ≥ 7` we may read off the edge
assignment; the numeric side condition `6 ≤ k` is recorded explicitly. -/
theorem six_le_of_seven_le {k : ℕ} (hk : 7 ≤ k) : 6 ≤ k := by
  omega

end OMAFlowStep

theorem OMA.solution : OMA.R_opg_bouchets_6_flow_conjecture_R1_H2_R1.H2 := by
  intro V E _ _ _ src tgt inSrc inTgt _hV _hsame _huniq hflow
  obtain ⟨k, φ, hk, hφ⟩ := hflow
  exact ⟨φ, hφ⟩
