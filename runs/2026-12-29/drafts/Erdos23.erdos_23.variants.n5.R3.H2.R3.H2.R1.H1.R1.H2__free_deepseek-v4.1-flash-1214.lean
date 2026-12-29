import OMAReductions.R_Erdos23_erdos_23_variants_n5_R3_H2_R3_H2_R1_H1_R1

open OMA.R_Erdos23_erdos_23_variants_n5_R3_H2_R3_H2_R1_H1_R1 Finset SimpleGraph

theorem OMA.solution : OMA.R_Erdos23_erdos_23_variants_n5_R3_H2_R3_H2_R1_H1_R1.H2 := by
  unfold OMA.R_Erdos23_erdos_23_variants_n5_R3_H2_R3_H2_R1_H1_R1.H2
  intro G h01 htriangle S hScard hnoColoring
  classical
  let edgeCount : (Fin 25 → Bool) → ℕ := fun b =>
    ∑ i ∈ S, ∑ j ∈ S, if b i = b j then (if G.Adj i j then 1 else 0) else 0
  have hFinite : Finite (Fin 25 → Bool) := by
    infer_instance
  obtain ⟨b, hb⟩ := Finite.exists_min edgeCount
  refine ⟨b, ?_⟩
  change edgeCount b ≤ 38
  by_contra hbound
  have hgt : 38 < edgeCount b := Nat.lt_of_not_ge hbound
  have hswap : edgeCount (fun x => !b x) = edgeCount b := by
    dsimp [edgeCount]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    by_cases hij : b i = b j
    · have hnot : !b i = !b j := by
        simp [hij]
      simp [hij, hnot]
    · have hnot : !b i ≠ !b j := by
        intro h
        apply hij
        simpa using congrArg Bool.not h
      simp [hij, hnot]
  have hle := hb (fun x => !b x)
  rw [hswap] at hle
  omega
