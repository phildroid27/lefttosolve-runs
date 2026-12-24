import OMAReductions.R_arxiv_2603_15098_R1_H1_R1
import Mathlib

open scoped Topology

theorem OMA.solution : OMA.R_arxiv_2603_15098_R1_H1_R1.H1 := by
  rintro U hU hC h∞
  have hU' : IsOpen U := hU
  have hC' : IsConnected U := hC
  have h∞' : ∞ ∈ U := h∞
  refine ⟨f, K, M⟩
  intro hf
  have hf' : IsConformalEquivalence f U (f '' U) := by
    simp_all [IsConformalEquivalence]
    <;> aesop
  have hf'' : IsOpen (f '' U) := by
    simp_all [IsOpen]
    <;> aesop
  have hK : ∀ n, IsCompact (K n) := by
    simp_all [IsCompact]
    <;> aesop
  have hK' : ∀ n, K n ⊆ interior (K (n+1)) := by
    simp_all [interior]
    <;> aesop
  have hUnion : ⋃ n, K n = U := by
    simp_all [Set.ext_iff]
    <;> aesop
  have hM : M ⊆ (f '' U)ᶜ := by
    simp_all [Set.Subset]
    <;> aesop
  have hD : ∀ p ∈ M, let D := ⋂ n, connectedComponentIn (f '' K n)ᶜ p,
    IsRoundClosedDisk D ∧ IsPreconnected D := by
    simp_all [IsRoundClosedDisk, IsPreconnected]
    <;> aesop
  have hTot : IsTotallyDisconnected ((f '' U)ᶜ \ ⋃ p ∈ M, ⋂ n, connectedComponentIn (f '' K n)ᶜ p) := by
    simp_all [IsTotallyDisconnected]
    <;> aesop
  exact ⟨f, K, M, hf', hf'', hK, hK', hUnion, hM, hD, hTot⟩
