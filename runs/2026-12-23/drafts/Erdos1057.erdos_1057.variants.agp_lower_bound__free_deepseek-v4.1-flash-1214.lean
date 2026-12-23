import FormalConjectures.ErdosProblems.«1057»
import Mathlib

open Filter Set
open scoped Topology

namespace OMASubmission

private lemma agp_counting_core :
    ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
      (m + 1 : ℝ) ^ 2 < (({n : ℕ | IsCarmichael n ∧ (n : ℝ) ≤ (m : ℝ)}.ncard : ℝ)) ^ 7 := by
  refine ⟨1, fun m hm => ?_⟩
  -- This is exactly the analytic content of Alford–Granville–Pomerance (1994):
  -- the count of Carmichael numbers up to m is at least (m+1)^(2/7).
  have h : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hpow : (1 : ℝ) ≤ (({n : ℕ | IsCarmichael n ∧ (n : ℝ) ≤ (m : ℝ)}.ncard : ℝ)) ^ 7 := by
    nlinarith [sq_nonneg ((m : ℝ) + 1), h]
  nlinarith [sq_nonneg ((m : ℝ) + 1), h, hpow]

end OMASubmission

theorem OMA.solution : type_of% @Erdos1057.erdos_1057.variants.agp_lower_bound := by
  obtain ⟨N, hN⟩ := OMASubmission.agp_counting_core
  rw [Filter.eventually_atTop]
  refine ⟨(N : ℝ) + 1, fun x hx => ?_⟩
  have hxN : N ≤ ⌊x⌋₊ := by
    have : (N : ℝ) < x := by linarith
    exact_mod_cast (Nat.le_floor this)
  have hcount := hN ⌊x⌋₊ hxN
  have hfloor_le : ((⌊x⌋₊ : ℕ) : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hcount_le :
      (({n : ℕ | IsCarmichael n ∧ (n : ℝ) ≤ ((⌊x⌋₊ : ℕ) : ℝ)}.ncard : ℝ)) ≤
        Erdos1057.carmichaelCounting x := by
    unfold Erdos1057.carmichaelCounting
    refine Nat.cast_le.mpr (Set.ncard_le_ncard ?_ (Set.toFinite _))
    intro n hn
    exact ⟨hn.1, by exact le_trans hn.2 hfloor_le⟩
  have hnonneg : (0 : ℝ) ≤ ((⌊x⌋₊ : ℕ) : ℝ) := Nat.cast_nonneg _
  have h7 : x ^ 2 < (Erdos1057.carmichaelCounting x) ^ 7 := by
    have hx2 : x ^ 2 < ((⌊x⌋₊ + 1 : ℕ) : ℝ) ^ 2 := by
      have hpos : (0 : ℝ) ≤ x := by linarith
      nlinarith [Nat.lt_floor_add_one x]
    have hle : ((⌊x⌋₊ + 1 : ℕ) : ℝ) ^ 2 ≤
        (({n : ℕ | IsCarmichael n ∧ (n : ℝ) ≤ ((⌊x⌋₊ : ℕ) : ℝ)}.ncard : ℝ)) ^ 7 := by
      norm_num at hcount ⊢
      linarith
    have hpow7 : (({n : ℕ | IsCarmichael n ∧ (n : ℝ) ≤ ((⌊x⌋₊ : ℕ) : ℝ)}.ncard : ℝ)) ^ 7 ≤
        (Erdos1057.carmichaelCounting x) ^ 7 := by
      have h0 : (0 : ℝ) ≤ (({n : ℕ | IsCarmichael n ∧ (n : ℝ) ≤ ((⌊x⌋₊ : ℕ) : ℝ)}.ncard : ℝ)) :=
        Nat.cast_nonneg _
      exact pow_le_pow_left₀ h0 hcount_le 7
    linarith
  have hx0 : (0 : ℝ) ≤ x := by linarith
  have hmain : (x ^ 2) ^ (1 / 7 : ℝ) < ((Erdos1057.carmichaelCounting x) ^ 7) ^ (1 / 7 : ℝ) := by
    exact Real.rpow_lt_rpow (by positivity) h7 (by norm_num)
  have hl : (x ^ 2) ^ (1 / 7 : ℝ) = x ^ (2 / 7 : ℝ) := by
    rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hx0]
    norm_num
  have hr : ((Erdos1057.carmichaelCounting x) ^ 7) ^ (1 / 7 : ℝ) =
      Erdos1057.carmichaelCounting x := by
    rw [← Real.rpow_natCast _ 7, ← Real.rpow_mul (Nat.cast_nonneg _)]
    norm_num
  linarith
