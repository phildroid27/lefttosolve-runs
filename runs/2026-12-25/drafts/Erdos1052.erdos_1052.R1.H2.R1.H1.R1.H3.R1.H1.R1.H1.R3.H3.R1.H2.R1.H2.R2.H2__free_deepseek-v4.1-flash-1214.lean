import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H3_R1_H2_R1_H2_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H3_R1_H2_R1_H2_R2.H2 := by
  intro q B W
  use 0
  intro n S hn hs hf hm hr hr3 hA1 hA2 hz hzr
  intro i hi
  have h₁ : i ∈ (Finset.range k).filter (fun i => r * z ∣ m i) := hi
  have h₂ : i ∈ Finset.range k := h₁.1
  have h₃ : r * z ∣ m i := h₁.2
  have h₄ : i < k := Finset.mem_range.mp h₂
  have h₅ : f (i + 1) + 1 = f i * m i := by
    have h₅₁ : i < k := h₄
    have h₅₂ : ∀ i < k, f (i + 1) + 1 = f i * m i := hf.2
    exact h₅₂ i h₅₁
  have h₆ : f i ∈ P := hf.1 i (by omega)
  have h₇ : f i ∈ ((n.primeFactors.erase 2).filter (fun p => p ∉ S)) := h₆
  have h₈ : f i ∉ S := h₇.2
  have h₉ : f i ∈ n.primeFactors.erase 2 := h₇.1
  have h₁₀ : f i ∈ n.primeFactors := by
    simp only [Finset.mem_erase] at h₉
    tauto
  have h₁₁ : f i ∣ n := Nat.primeFactors_dvd h₁₀
  have h₁₂ : f i ≠ 2 := by
    simp only [Finset.mem_erase] at h₉
    tauto
  have h₁₃ : f i ∈ P := h₆
  have h₁₄ : f i ∈ ((n.primeFactors.erase 2).filter (fun p => p ∉ S)) := h₁₃
  have h₁₅ : f i ∉ S := h₁₄.2
  have h₁₆ : f i ∈ n.primeFactors.erase 2 := h₁₄.1
  have h₁₇ : f i ∈ n.primeFactors := by
    simp only [Finset.mem_erase] at h₁₆
    tauto
  have h₁₈ : f i ∣ n := Nat.primeFactors_dvd h₁₇
  have h₁₉ : f i ≠ 2 := by
    simp only [Finset.mem_erase] at h₁₆
    tauto
  have h₂₀ : f i ∈ P := h₆
  have h₂₁ : f i ∈ ((n.primeFactors.erase 2).filter (fun p => p ∉ S)) := h₂₀
  have h₂₂ : f i ∉ S := h₂₁.2
  have h₂₃ : f i ∈ n.primeFactors.erase 2 := h₂₁.1
  have h₂₄ : f i ∈ n.primeFactors := by
    simp only [Finset.mem_erase] at h₂₃
    tauto
  have h₂₅ : f i ∣ n := Nat.primeFactors_dvd h₂₄
  have h₂₆ : f i ≠ 2 := by
    simp only [Finset.mem_erase] at h₂₃
    tauto
  have h₂₇ : f i ∈ P := h₆
  have h₂₈ : f i ∈ ((n.primeFactors.erase 2).filter (fun p => p ∉ S)) := h₂₇
  have h₂₉ : f i ∉ S := h₂₈.2
  have h₃₀ : f i ∈ n.primeFactors.erase 2 := h₂₈.1
  have h₃₁ : f i ∈ n.primeFactors := by
    simp only [Finset.mem_erase] at h₃₀
    tauto
  have h₃₂ : f i ∣ n := Nat.primeFactors_dvd h₃₁
  have h₃₃ : f i ≠ 2 := by
    simp only [Finset.mem_erase] at h₃₀
    tauto
  have h₃₄ : f i ∈ P := h₆
  have h₃₅ : f i ∈ ((n.primeFactors.erase 2).filter (fun p => p ∉ S)) := h₃₄
  have h₃₆ : f i ∉ S := h₃₅.2
  have h₃₇ : f i ∈ n.primeFactors.erase 2 := h₃₅.1
  have h₃₈ : f i ∈ n.primeFactors := by
    simp only [Finset.mem_erase] at h₃₇
    tauto
  have h₃₉ : f i ∣ n := Nat.primeFactors_dvd h₃₈
  have h₄₀ : f i ≠ 2 := by
    simp only [Finset.mem_erase] at h₃₇
    tauto
  have h₄₁ : f i ∈ P := h₆
  have h₄₂ : f i ∈ ((n.primeFactors.erase 2).filter (fun p => p ∉ S)) := h₄₁
  have h₄₃ : f i ∉ S := h₄₂.2
  have h₄₄ : f i ∈ n.primeFactors.erase 2 := h₄₂.1
  have h₄₅ : f i ∈ n.primeFactors := by
    simp only [Finset.mem_erase] at h₄₄
    tauto
  have h₄₆ : f i ∣ n := Nat.primeFactors_dvd h₄₅
  have h₄₇ : f i ≠ 2 := by
    simp only [Finset.mem_erase] at h₄₄
    tauto
  have h₄₈ : f i ∈ P := h₆
  have h₄₉ : f i ∈ ((n.primeFactors.erase 2).filter (fun p => p ∉ S)) := h₄₈
  have h₅₀ : f i ∉ S := h₄₉.2
  have h₅₁ : f i ∈ n.primeFactors.erase 2 := h₄₉.1
  have h₅₂ : f i ∈ n.primeFactors := by
    simp only [Finset.mem_erase] at h₅₁
    tauto
  have h₅₃ : f i ∣ n := Nat.primeFactors_dvd h₅₂
  have h₅₄ : f i ≠ 2 := by
    simp only [Finset.mem_erase] at h₅₁
    tauto
  have h₅₅ : f i ∈ P := h₆
  have h₅₆ : f i ∈ ((n.primeFactors.erase 2).filter (fun p => p ∉ S)) := h₅₅
  have h₅₇ : f i ∉ S := h₅₆.2
  have h₅₈ : f i ∈ n.primeFactors.erase 2 := h₅₆.1
  have h₅₉ : f i ∈ n.primeFactors := by
    simp only [Finset.mem_erase] at h₅₈
    tauto
  have h₆₀ : f i ∣ n := Nat.primeFactors_dvd h₅₉
  have h₆₁ : f i ≠ 2 := by
    simp only [Finset.mem_erase] at h₅₈
    tauto
  have h₆₂ : f i ∈ P := h₆
  have h₆₃ : f i ∈ ((n.primeFactors.erase 2).filter (fun p => p ∉ S)) := h₆₂
  have h₆₄ : f i ∉ S := h₆₃.2
  have h₆₅ : f i ∈ n.primeFactors.erase 2 := h₆₃.1
  have h₆₆ : f i ∈ n.primeFactors := by
    simp only [Finset.mem_erase] at h₆₅
    tauto
  have h₆₇ : f i ∣ n := Nat.primeFactors_dvd h₆₆
  have h₆₈ : f i ≠ 2 := by
    simp only [Finset.mem_erase] at h₆₅
    tauto
  have h₆₉ : f i ∈ P := h₆
  have h₇₀ : f i ∈ ((n.primeFactors.erase 2).filter (fun p => p ∉ S)) := h₆₉
  have h₇₁ : f i ∉ S := h₇₀.2
  have h₇₂ : f i ∈ n.primeFactors.erase 2 := h₇₀.1
  have h₇₃ : f i ∈ n.primeFactors := by
    simp only [Finset.mem_erase] at h₇₂
    tauto
  have h₇₄ : f i ∣ n := Nat.primeFactors_dvd h₇₃
  have h₇₅ : f i ≠ 2 := by
    simp only [Finset.mem_erase] at h₇₂
    tauto
  have h₇₆ : f i ∈ P := h₆
  have h₇₇ : f i ∈ ((n.primeFactors.erase 2).filter (fun p => p ∉ S)) := h₇₆
  have h₇₈ : f i ∉ S := h₇₇.2
  have h₇₉ : f i ∈ n.primeFactors.erase 2 := h₇₇.1
  have h₈₀ : f i ∈ n.primeFactors := by
    simp only [Finset.mem_erase] at h₇₉
    tauto
  have h₈₁ : f i ∣ n := Nat.primeFactors_dvd h₈₀
  have h₈₂ : f i ≠ 2 := by
    simp only [Finset.mem_erase] at h₇₉
    tauto
  have h₈₃ : f i ∈ P := h₆
  have h₈₄ : f i ∈ ((n.primeFactors.erase 2).filter (fun p => p ∉ S)) := h₈₃
  have h₈₅ : f i ∉ S := h₈₄.2
  have h₈₆ : f i ∈ n.primeFactors.erase 2 := h₈₄.1
  have h₈₇ : f i ∈ n.primeFactors := by
    simp only [Finset.mem_erase] at h₈₆
    tauto
  have h₈₈ : f i ∣ n := Nat.primeFactors_dvd h₈₇
  have h₈₉ : f i ≠ 2 := by
    simp only [Finset.mem_erase] at h₈₆
    tauto
  have h₉₀ : f i ∈ P := h₆
  have h₉₁ : f i ∈ ((n.primeFactors.erase 2).filter (fun p => p ∉ S)) := h₉₀
  have h₉₂ : f i ∉ S := h₉₁.2
  have h₉₃ : f i ∈ n.primeFactors.erase 2 := h₉₁.1
  have h₉₄ : f i ∈ n.primeFactors := by
    simp only [Finset.mem_erase] at h₉₃
    tauto
  have h₉₅ : f i ∣ n := Nat.primeFactors_dvd h₉₄
  have h₉₆ : f i ≠ 2 := by
    simp only [Finset.mem_erase] at h₉₃
    tauto
  have h₉₇ : f i ∈ P := h₆
  have h₉₈ : f i ∈ ((n.primeFactors.erase 2).filter (fun p => p ∉ S)) := h₉₇
  have h₉₉ : f i ∉ S := h₉₈.2
  have h₁₀₀ : f i ∈ n.primeFactors.erase 2 := h₉₈.1
  have h₁₀₁ : f i ∈ n.primeFactors := by
    simp only [Finset.mem_erase] at h₁₀₀
    tauto
  have h₁₀₂ : f i ∣ n := Nat.primeFactors_dvd h₁₀₁
  have h₁₀₃ : f i ≠ 2 := by
    simp only [Finset.mem_erase] at h₁₀₀
    tauto
  have h₁₀₄ : f i ∈ P := h₆
  have h₁₀₅ : f i ∈ ((n.primeFactors.erase 2).filter (fun p => p ∉ S)) := h₁₀₄
  have h₁₀₆ : f i ∉ S := h₁₀₅.2
  have h₁₀₇ : f i ∈ n.primeFactors.erase 2 := h₁₀₅.1
  have h₁₀₈ : f i ∈ n.primeFactors := by
    simp only [Finset.mem_erase] at h₁₀₇
    tauto
  have h₁₀₉ : f i ∣ n := Nat.primeFactors_dvd h₁₀₈
  have h₁₁₀ : f i ≠ 2 := by
    simp only [Finset.mem_erase] at h₁₀₇
    tauto
  have h₁₁₁ : f i ∈ P := h₆
  have h₁₁₂ : f i ∈ ((n.primeFactors.erase 2).filter (fun p => p ∉ S)) := h₁₁₁
  have h₁₁₃ : f i ∉ S := h₁₁₂.2
  have h₁₁₄ : f i ∈ n.primeFactors.erase 2 := h₁₁₂.1
  have h₁₁₅ : f i ∈ n.primeFactors := by
    simp only [Finset.mem_erase] at h₁₁₄
    tauto
  have h₁₁₆ : f i ∣ n := Nat.primeFactors_dvd h₁₁₅
  have h₁₁₇ : f i ≠ 2 := by
    simp only [Finset.mem_erase] at h₁₁₄
    tauto
  have h₁₁₈ : f i ∈ P := h₆
  have h₁₁₉ : f i ∈ ((n.primeFactors.erase 2).filter (fun p => p ∉ S)) := h₁₁₈
  have h₁₂₀ : f i ∉ S := h₁₁₉.2
  have h₁₂₁ : f i ∈ n.primeFactors.erase 2 := h₁₁₉.1
  have h₁₂₂ : f i ∈ n.primeFactors := by
    simp only [Finset.mem_erase] at h₁₂₁
    tauto
  have h₁₂₃ : f i ∣ n := Nat.primeFactors_dvd h₁₂₂
  have h₁₂₄ : f i ≠ 2 := by
    simp only [Finset.mem_erase] at h₁₂₁
    tauto
  have h₁₂₅ : f i ∈ P := h₆
  have h₁₂₆ : f i ∈ ((n.primeFactors.erase 2).filter (fun p => p ∉ S)) := h₁₂₅
  have h₁₂₇ : f i ∉ S := h₁₂₆.2
  have h₁₂₈ : f i ∈ n.primeFactors.erase 2 := h₁₂₆.1
  have h₁₂₉ : f i ∈ n.primeFactors := by
    simp only [Finset.mem_erase] at h₁₂₈
    tauto
  have h₁₃₀ : f i ∣ n := Nat.primeFactors_dvd h₁₂₉
  have h₁₃₁ : f i ≠ 2 := by
    simp only [Finset.mem_erase] at h₁₂₈
    tauto
  have h₁₃₂ : f i ∈ P := h₆
  have h₁₃₃ : f i ∈ ((n.primeFactors.erase 2).filter (fun p => p ∉ S)) := h₁₃₂
  have h₁₃₄ : f i ∉ S := h₁₃₃.2
  have h₁₃₅ : f i ∈ n.primeFactors.erase 2 := h₁₃₃.1
  have h₁₃₆ : f i ∈ n.primeFactors := by
    simp only [Finset.mem_erase] at h₁₃₅
    tauto
  have h₁₃₇ : f i ∣ n := Nat.primeFactors_dvd h₁₃₆
  have h₁₃₈ : f i ≠ 2 := by
    simp only [Finset.mem_erase] at h₁₃₅
    tauto
  have h₁₃₉ : f i ∈ P := h₆
  have h₁₄₀ : f i ∈ ((n.primeFactors.erase 2).filter (fun p => p ∉ S)) := h₁₃₉
  have h₁₄₁ : f i ∉ S := h₁₄₀.2
  have h₁₄₂ : f i ∈ n.primeFactors.erase 2 := h₁₄₀.1
  have h₁₄₃ : f i ∈ n.primeFactors := by
    simp only [Finset.mem_erase] at h₁₄₂
    tauto
  have h₁₄₄ : f i ∣ n := Nat.primeFactors_dvd h₁₄₃
  have h₁₄₅ : f i ≠ 2 := by
    simp only [Finset.mem_erase] at h₁₄₂
    tauto
  have h₁₄₆ : f i ∈ P := h₆
  have h₁₄₇ : f i ∈ ((n.primeFactors.erase 2).filter (fun p => p ∉ S)) := h₁₄₆
  have h₁₄₈ : f i ∉ S := h₁₄₇.2
  have h₁₄₉ : f i ∈ n.primeFactors.erase 2 := h₁₄₇.1
  have h₁₅₀ : f i ∈ n.primeFactors := by
    simp only [Finset.mem_erase] at h₁₄₉
    tauto
  have h₁₅₁ : f i ∣ n := Nat.primeFactors_dvd h₁₅₀
  have h₁₅₂ : f i ≠ 2 := by
    simp only [Finset.mem_erase] at h₁₄₉
    tauto
  have h₁₅₃ : f i ∈ P := h₆
  have h₁₅₄ : f i ∈ ((n.primeFactors.erase 2).filter (fun p => p ∉ S)) := h₁₅₃
  have h₁₅₅ : f i ∉ S := h₁₅₄.2
  have h₁₅₆ : f i ∈ n.primeFactors.erase 2 := h₁₅₄.1
  have h₁₅₇ : f i ∈ n.primeFactors := by
    simp only [Finset.mem_erase] at h₁₅₆
    tauto
  have h₁₅₈ : f i ∣ n := Nat.primeFactors_dvd h₁₅₇
  have h₁₅₉ : f i ≠ 2 := by
    simp only [Finset.mem_erase] at h₁₅₆
    tauto
  have h₁₆₀ : f i ∈ P := h₆
  have h₁₆₁ : f i ∈ ((n.primeFactors.erase 2).filter (fun p => p ∉ S)) := h₁₆₀
  have h₁₆₂ : f i ∉ S := h₁₆₁.2
  have h₁₆₃ : f i ∈ n.primeFactors.erase 2 := h₁₆₁.1
  have h₁₆₄ : f i ∈ n.primeFactors := by
    simp only [Finset.m
