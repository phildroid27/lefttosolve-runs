import OMAReductions.R_Erdos50_erdos_50_R2_H1_R2

open OMA.R_Erdos50_erdos_50_R2_H1_R2

set_option maxHeartbeats 400000 in
theorem OMA.solution : OMA.R_Erdos50_erdos_50_R2_H1_R2.H1 := by
  unfold OMA.R_Erdos50_erdos_50_R2_H1_R2.H1
  intro f hf x hx hrat hxirr hB hC
  intro h
  rcases h with ⟨y, hy, hderiv⟩
  have hxmem : x ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hx
  have hcont : ContinuousWithinAt f (Set.Icc (0 : ℝ) 1) x :=
    hderiv.continuousWithinAt
  have hzero_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
    constructor <;> norm_num
  have hone_mem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
    constructor <;> norm_num
  have hzero_set : {n : ℕ | (Nat.totient n : ℝ) < (0 : ℝ) * n} = (∅ : Set ℕ) := by
    ext n
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    have ht : (0 : ℝ) ≤ (Nat.totient n : ℝ) := by positivity
    nlinarith
  have hzero_density := hf 0 hzero_mem
  rw [hzero_set] at hzero_density
  have hzero : f 0 = 0 := hzero_density.unique
  have hone_set : {n : ℕ | (Nat.totient n : ℝ) < (1 : ℝ) * n} =
      {n : ℕ | 1 < n} := by
    ext n
    simp only [Set.mem_setOf_eq, one_mul]
    constructor
    · intro hlt
      by_contra hn
      have hn' : n = 0 ∨ n = 1 := by omega
      rcases hn' with rfl | rfl
      · simp at hlt
      · simp at hlt
    · intro hgt
      have ht : (Nat.totient n : ℝ) ≤ n := by
        exact_mod_cast Nat.totient_le n
      have hn : (1 : ℝ) < n := by exact_mod_cast hgt
      linarith
  have hone_density := hf 1 hone_mem
  rw [hone_set] at hone_density
  have hone : f 1 = 1 := by
    have hd : ({n : ℕ | 1 < n} : Set ℕ).HasDensity 1 := hone_density
    exact hd.unique
  have hxx0 : x ≠ 0 := ne_of_gt hx.1
  have hxx1 : x ≠ 1 := ne_of_lt hx.2
  have hderiv0 : HasDerivWithinAt f y (Set.Icc (0 : ℝ) 1) 0 := by
    have hsub : Set.Icc (0 : ℝ) 1 ⊆ Set.Icc (0 : ℝ) 1 := Subset.rfl
    exact hderiv
  have hderiv1 : HasDerivWithinAt f y (Set.Icc (0 : ℝ) 1) 1 := by
    exact hderiv
  have hderiv_unique0 : y = 0 := by
    have hconst : HasDerivWithinAt (fun _ : ℝ => (0 : ℝ)) 0
        (Set.Icc (0 : ℝ) 1) 0 := by
      simpa using (hasDerivWithinAt_const (x := (0 : ℝ)) (c := (0 : ℝ))
        (s := Set.Icc (0 : ℝ) 1))
    have heq : (fun _ : ℝ => (0 : ℝ)) = f := by
      funext z
      by_cases hz : z ∈ Set.Icc (0 : ℝ) 1
      · have hz0 : z = 0 := by
          have hzle : z ≤ 1 := hz.2
          have hzge : 0 ≤ z := hz.1
          by_contra
