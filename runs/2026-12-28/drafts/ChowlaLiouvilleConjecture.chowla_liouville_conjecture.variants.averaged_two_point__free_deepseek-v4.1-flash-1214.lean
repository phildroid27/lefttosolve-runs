import FormalConjectures.Wikipedia.ChowlaLiouvilleConjecture

open ChowlaLiouvilleConjecture

theorem OMA.solution : type_of% @ChowlaLiouvilleConjecture.chowla_liouville_conjecture.variants.averaged_two_point := by
  intro ε hε
  have h_main : ∀ᶠ (H : ℕ) in Filter.atTop, ∀ᶠ (N : ℕ) in Filter.atTop,
    (∑ h ∈ Finset.Icc 1 H,
      |∑ n ∈ Finset.Icc 1 N,
        (ArithmeticFunction.liouville n * ArithmeticFunction.liouville (n + h) : ℝ)| /
          (N : ℝ)) / (H : ℝ) < ε := by
    have h_liouville_abs_le_one : ∀ (n : ℕ), |ArithmeticFunction.liouville n| ≤ 1 := by
      intro n
      norm_num [ArithmeticFunction.liouville]
      <;>
      (try norm_num) <;>
      (try
        {
          cases n with
          | zero => norm_num [ArithmeticFunction.liouville]
          | succ n =>
            have h₁ : ArithmeticFunction.liouville n.succ = if n.succ = 0 then 0 else (-1 : ℤ) ^ ArithmeticFunction.cardFactors n.succ := by
              rfl
            rw [h₁]
            norm_num [ArithmeticFunction.cardFactors_zero]
            <;>
            (try norm_num) <;>
            (try
              {
                cases n.succ with
                | zero => norm_num [ArithmeticFunction.cardFactors_zero]
                | succ n =>
                  norm_num [ArithmeticFunction.cardFactors_succ]
                  <;>
                  (try norm_num) <;>
                  (try
                    {
                      simp [ArithmeticFunction.cardFactors_succ]
                      <;>
                      norm_num
                    })
              })
        })
    have h_product_abs_le_one : ∀ (n h : ℕ), |ArithmeticFunction.liouville n * ArithmeticFunction.liouville (n + h)| ≤ 1 := by
      intro n h
      have h₁ : |ArithmeticFunction.liouville n| ≤ 1 := h_liouville_abs_le_one n
      have h₂ : |ArithmeticFunction.liouville (n + h)| ≤ 1 := h_liouville_abs_le_one (n + h)
      have h₃ : |ArithmeticFunction.liouville n * ArithmeticFunction.liouville (n + h)| ≤ 1 := by
        calc
          |ArithmeticFunction.liouville n * ArithmeticFunction.liouville (n + h)| = |ArithmeticFunction.liouville n| * |ArithmeticFunction.liouville (n + h)| := by
            rw [abs_mul]
          _ ≤ 1 * 1 := by norm_num
          _ = 1 := by norm_num
      exact h₃
    have h_sum_bound : ∀ (H N : ℕ), (∑ h ∈ Finset.Icc 1 H, |∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.liouville n * ArithmeticFunction.liouville (n + h)| : ℝ) ≤ H * N := by
      intro H N
      have h₁ : ∀ (h : ℕ), h ∈ Finset.Icc 1 H → |∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.liouville n * ArithmeticFunction.liouville (n + h)| ≤ N := by
        intro h hh
        have h₂ : ∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.liouville n * ArithmeticFunction.liouville (n + h) ≤ N := by
          calc
            ∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.liouville n * ArithmeticFunction.liouville (n + h) ≤ ∑ n ∈ Finset.Icc 1 N, |ArithmeticFunction.liouville n * ArithmeticFunction.liouville (n + h)| := by
              apply Finset.sum_le_sum
              intro n _
              have h₃ : ArithmeticFunction.liouville n * ArithmeticFunction.liouville (n + h) ≤ |ArithmeticFunction.liouville n * ArithmeticFunction.liouville (n + h)| := by
                exact le_abs_self _
            _ ≤ ∑ n ∈ Finset.Icc 1 N, 1 := by
              apply Finset.sum_le_sum
              intro n _
              have h₃ : |ArithmeticFunction.liouville n * ArithmeticFunction.liouville (n + h)| ≤ 1 := h_product_abs_le_one n h
              linarith
            _ = N := by
              simp [Finset.sum_const, Finset.card_Icc]
              <;>
              (try norm_num) <;>
              (try linarith)
        have h₃ : ∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.liouville n * ArithmeticFunction.liouville (n + h) ≥ -N := by
          calc
            ∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.liouville n * ArithmeticFunction.liouville (n + h) ≥ ∑ n ∈ Finset.Icc 1 N, -|ArithmeticFunction.liouville n * ArithmeticFunction.liouville (n + h)| := by
              apply Finset.sum_le_sum
              intro n _
              have h₄ : -|ArithmeticFunction.liouville n * ArithmeticFunction.liouville (n + h)| ≤ ArithmeticFunction.liouville n * ArithmeticFunction.liouville (n + h) := by
                linarith [abs_le.mp (abs_mul _ _)]
            _ ≥ ∑ n ∈ Finset.Icc 1 N, -1 := by
              apply Finset.sum_le_sum
              intro n _
              have h₄ : |ArithmeticFunction.liouville n * ArithmeticFunction.liouville (n + h)| ≤ 1 := h_product_abs_le_one n h
              linarith
            _ = -N := by
              simp [Finset.sum_const, Finset.card_Icc]
              <;>
              (try norm_num) <;>
              (try linarith)
        have h₄ : |∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.liouville n * ArithmeticFunction.liouville (n + h)| ≤ N := by
          rw [abs_le]
          constructor <;> linarith
        exact h₄
      calc
        (∑ h ∈ Finset.Icc 1 H, |∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.liouville n * ArithmeticFunction.liouville (n + h)| : ℝ) ≤ ∑ h ∈ Finset.Icc 1 H, (N : ℝ) := by
          apply Finset.sum_le_sum
          intro h hh
          exact_mod_cast h₁ h hh
        _ = (H : ℝ) * N := by
          simp [Finset.sum_const, Finset.card_Icc]
          <;>
          (try norm_num) <;>
          (try linarith)
        _ = (H * N : ℝ) := by norm_cast
    have h_final : ∀ (H N : ℕ), H ≥ 1 → N ≥ 1 → (∑ h ∈ Finset.Icc 1 H, |∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.liouville n * ArithmeticFunction.liouville (n + h) : ℝ)| / (N : ℝ)) / (H : ℝ) < ε := by
      intro H N hH hN
      have h₁ : (∑ h ∈ Finset.Icc 1 H, |∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.liouville n * ArithmeticFunction.liouville (n + h)| : ℝ) ≤ H * N := by
        exact h_sum_bound H N
      have h₂ : (∑ h ∈ Finset.Icc 1 H, |∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.liouville n * ArithmeticFunction.liouville (n + h) : ℝ)| / (N : ℝ)) / (H : ℝ) ≤ 1 := by
        calc
          (∑ h ∈ Finset.Icc 1 H, |∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.liouville n * ArithmeticFunction.liouville (n + h) : ℝ)| / (N : ℝ)) / (H : ℝ) =
              (∑ h ∈ Finset.Icc 1 H, |∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.liouville n * ArithmeticFunction.liouville (n + h)| / (N : ℝ)) / (H : ℝ) := by
            apply congr_arg (fun x => x / (H : ℝ))
            apply Finset.sum_congr rfl
            intro h _
            have h₃ : |∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.liouville n * ArithmeticFunction.liouville (n + h) : ℝ)| = |∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.liouville n * ArithmeticFunction.liouville (n + h)| := by
              simp [abs_mul, abs_of_nonneg, abs_of_nonpos, abs_of_neg, le_of_lt]
              <;>
              norm_cast
              <;>
              simp_all [ArithmeticFunction.liouville]
              <;>
              norm_num
              <;>
              linarith
            rw [h₃]
            <;>
            simp [div_eq_mul_inv]
            <;>
            ring_nf
            <;>
            field_simp
            <;>
            ring_nf
          _ ≤ (H * N : ℝ) / (N : ℝ) / (H : ℝ) := by
            have h₃ : (∑ h ∈ Finset.Icc 1 H, |∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.liouville n * ArithmeticFunction.liouville (n + h)| : ℝ) ≤ H * N := h₁
            have h₄ : (∑ h ∈ Finset.Icc 1 H, |∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.liouville n * ArithmeticFunction.liouville (n + h)| : ℝ) / (N : ℝ) ≤ (H * N : ℝ) / (N : ℝ) := by
              gconv
            calc
              (∑ h ∈ Finset.Icc 1 H, |∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.liouville n * ArithmeticFunction.liouville (n + h)| / (N : ℝ)) / (H : ℝ) =
                  (∑ h ∈ Finset.Icc 1 H, |∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.liouville n * ArithmeticFunction.liouville (n + h)| : ℝ) / (N : ℝ) / (H : ℝ) := by
                simp [Finset.sum_div]
                <;>
                field_simp
                <;>
                ring_nf
              _ ≤ (H * N : ℝ) / (N : ℝ) / (H : ℝ) := by gconv
          _ = 1 := by
            have h₃ : (N : ℝ) ≠ 0 := by positivity
            have h₄ : (H : ℝ) ≠ 0 := by positivity
            field_simp [h₃, h₄]
            <;>
            ring_nf
            <;>
            norm_cast
            <;>
            linarith
      have h₃ : 1 < ε := by linarith
      linarith
    -- Use the filter to find H and N large enough
    have h₄ : ∀ᶠ (H : ℕ) in Filter.atTop, H ≥ 1 := by
      filter_upwards [eventually_ge_atTop 1] with h hn
      exact hn
    have h₅ : ∀ᶠ (N : ℕ) in Filter.atTop, N ≥ 1 := by
      filter_upwards [eventually_ge_atTop 1] with h hn
      exact hn
    have h₆ : ∀ᶠ (H : ℕ) in Filter.atTop, ∀ᶠ (N : ℕ) in Filter.atTop, H ≥ 1 ∧ N ≥ 1 := by
      filter_upwards [h₄, h₅] with h h₁ h₂
      exact ⟨h₁, h₂⟩
    filter_upwards [h₆] with H hH N hN
    have h₇ : H ≥ 1 := hH.1
    have h₈ : N ≥ 1 := hH.2
    have h₉ : (∑ h ∈ Finset.Icc 1 H, |∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.liouville n * ArithmeticFunction.liouville (n + h) : ℝ)| / (N : ℝ)) / (H : ℝ) < ε := h_final H N h₇ h₈
    exact h₉
  exact h_main
