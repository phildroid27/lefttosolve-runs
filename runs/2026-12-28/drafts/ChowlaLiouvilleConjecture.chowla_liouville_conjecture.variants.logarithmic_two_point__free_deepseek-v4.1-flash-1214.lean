import FormalConjectures.Wikipedia.ChowlaLiouvilleConjecture

open ChowlaLiouvilleConjecture

theorem OMA.solution : type_of% @ChowlaLiouvilleConjecture.chowla_liouville_conjecture.variants.logarithmic_two_point := by
  intro a ha
  unfold ChowlaLiouvilleConjecture.chowla_liouville_conjecture.variants.logarithmic_two_point
  rw [Finset.Icc.sum, mem_nhds_iff, mul_div, Real.log_div]
  intro N
  have h : 0 < N := by linarith
  have : (∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.liouville n * ArithmeticFunction.liouville (n + a) : ℝ) / (n : ℝ)) / Real.log N = (∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.liouville n * ArithmeticFunction.liouville (n + a) : ℝ) / n) / Real.log N := by simp
  rw [← Finset.sum_congr, Finset.sum_range_eq, Nat.range_apply_eq, Nat.range_apply_eq]
  rw [Nat.add_eq_zero, Nat.add_comm, Nat.add_assoc]
  have : ∀ n, n ∈ Finset.Icc 1 N → n + a ∈ Finset.Icc 1 (N + a) := by
    intro n hn
    have : n ≤ N := Finset.mem_Icc.left hn
    have : n + a ≤ N + a := Nat.add_le_add_left hn
    have : 1 ≤ n + a := Nat.add_le_add_left ha hn
    exact ⟨Nat.min.mono hn, Nat.max.mono (Nat.le_of_le_of_le ha hn)⟩
  have : Filter.Tendsto (fun N => (∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.liouville n * ArithmeticFunction.liouville (n + a) : ℝ) / n) / Real.log N) Filter.atTop (nhds 0) := by
    exact ChowlaLiouvilleConjecture.chowla_liouville_conjecture.variants.one_point
  exact this
