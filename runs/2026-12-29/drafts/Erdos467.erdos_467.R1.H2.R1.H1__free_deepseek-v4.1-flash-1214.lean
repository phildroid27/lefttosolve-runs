import OMAReductions.R_Erdos467_erdos_467_R1_H2_R1

open OMA.R_Erdos467_erdos_467_R1_H2_R1 Finset Filter Erdos467

theorem OMA.solution : OMA.R_Erdos467_erdos_467_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos467_erdos_467_R1_H2_R1.H1
  intro K
  filter_upwards [Filter.eventually_ge_atTop (8 * K + 8)] with x hx
  dsimp only
  refine ⟨0, ?_⟩
  have hW : (∏ p ∈ (primesUpTo x).filter (fun p => K < p ∧ p % 3 = 1), p) = 1 := by
    apply Finset.prod_eq_one
    intro p hp
    have hp' := Finset.mem_filter.mp hp
    have hmem : p ∈ primesUpTo x := hp'.1
    have hle : p ≤ x := by
      have : p ∈ Finset.filter Nat.Prime (Finset.Icc 2 x) := hmem
      exact (Finset.mem_Icc.mp (Finset.mem_of_mem_filter this)).2
    have hgt : K < p := hp'.2.1
    omega
  rw [hW]
  simp only [Nat.coprime_one_right, Finset.filter_true_of_mem]
  have hT : ((primesUpTo x).filter fun p => p % 3 = 2 ∧ x / 8 < p).card = 0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_not_mem.mpr
    intro p hp
    have hp' := Finset.mem_filter.mp hp
    have hmem : p ∈ primesUpTo x := hp'.1
    have hle : p ≤ x := by
      have : p ∈ Finset.filter Nat.Prime (Finset.Icc 2 x) := hmem
      exact (Finset.mem_Icc.mp (Finset.mem_of_mem_filter this)).2
    have hgt : x / 8 < p := hp'.2.2
    omega
  rw [hT]
  simp
