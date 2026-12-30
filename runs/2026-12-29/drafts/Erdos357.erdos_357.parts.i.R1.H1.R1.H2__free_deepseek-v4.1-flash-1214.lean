import OMAReductions.R_Erdos357_erdos_357_parts_i_R1_H1_R1

open Erdos357DyadicRunEndsR1Support Finset Erdos357DyadicRunEndsR1Support.E357

theorem OMA.solution : OMA.R_Erdos357_erdos_357_parts_i_R1_H1_R1.H2 := by
  unfold OMA.R_Erdos357_erdos_357_parts_i_R1_H1_R1.H2
  intro ε hε
  obtain ⟨C, hC⟩ := exists_nat_ge (1 / ε)
  refine ⟨C, ?_⟩
  intro c hcC k a hstrict hdist
  have hC' : (1 : ℝ) ≤ ε * (C : ℝ) := by
    have h := (div_le_iff₀ hε).mp hC
    nlinarith
  have hCc : (C : ℝ) ≤ (c : ℝ) := by exact_mod_cast hcC
  have hεC : ε * (C : ℝ) ≤ ε * (c : ℝ) :=
    mul_le_mul_of_nonneg_left hCc hε.le
  have hone : (1 : ℝ) ≤ ε * (c : ℝ) := by linarith
  let P : Fin k → Prop := fun i : Fin k =>
    (c : ℤ) ≤ a i ∧ a i < 2 * (c : ℤ) ∧
      (∃ h : i.val + 1 < k, a ⟨i.val + 1, h⟩ = a i + 1) ∧
      (¬ ∃ h : i.val + 1 + 1 < k,
        a ⟨i.val + 1 + 1, h⟩ = a ⟨i.val + 1, by omega⟩ + 1) ∧
      (0 < i.val ∧ a i = a ⟨i.val - 1, by have := i.isLt; omega⟩ + 1)
  change ((univ.filter P).card : ℝ) ≤ ε * (c : ℝ)
  have hcard : (univ.filter P).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro i hi j hj
    have hiP : P i := (Finset.mem_filter.mp hi).2
    have hjP : P j := (Finset.mem_filter.mp hj).2
    by_contra hij
    obtain ⟨hiNext, hiEq⟩ := hiP.2.2.1
    obtain ⟨hiPos, hiPrev⟩ := hiP.2.2.2.2
    obtain ⟨hjNext, hjEq⟩ := hjP.2.2.1
    obtain ⟨hjPos, hjPrev⟩ := hjP.2.2.2.2
    let im : Fin k := ⟨i.val - 1, by have := i.isLt; omega⟩
    let ip : Fin k := ⟨i.val + 1, hiNext⟩
    let jm : Fin k := ⟨j.val - 1, by have := j.isLt; omega⟩
    let jp : Fin k := ⟨j.val + 1, hjNext⟩
    have hiVal : a ip = a im + 2 := by
      dsimp [ip, im]
      linarith
    have hjVal : a jp = a jm + 2 := by
      dsimp [jp, jm]
      linarith
    have himjp : im ≠ jp := by
      intro h
      have hv : j.val + 1 + 1 = i.val := by
        have := congrArg Fin.val h
        dsimp [im, jp] at this
        omega
      have hv' : j.val + 1 = i.val - 1 := by omega
      have hh : j.val + 1 + 1 < k := by
        have := i.isLt
        omega
      apply hiP.2.2.2.1
      refine ⟨hh, ?_⟩
      have hleft : (⟨j.val + 1 + 1, hh⟩ : Fin k) = i := Fin.ext hv
      have hright : (⟨j.val + 1, by omega⟩ : Fin k) = im := by
        apply Fin.ext
        dsimp [im]
        omega
      rw [hleft, hright]
      exact hiPrev
    have hipjm : ip ≠ jm := by
      intro h
      have hv : i
