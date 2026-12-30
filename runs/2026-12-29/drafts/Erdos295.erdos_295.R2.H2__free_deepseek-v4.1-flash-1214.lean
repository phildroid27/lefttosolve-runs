import OMAReductions.R_Erdos295_erdos_295_R2

open OMA.R_Erdos295_erdos_295_R2 Filter Erdos295

theorem OMA.solution : OMA.R_Erdos295_erdos_295_R2.H2 := by
  unfold OMA.R_Erdos295_erdos_295_R2.H2
  intro C
  refine ⟨C + 4, ?_⟩
  intro δ hδ
  filter_upwards [Filter.eventually_ge_atTop (2 : ℕ)] with N hN
  intro hbounded
  have hNreal : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hexp : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
  have hcard : (k N : ℝ) ≤ (Real.exp 1 - 1) * N + C := by linarith
  have hpos : 0 < (k N : ℝ) - (Real.exp 1 - 1) * N + 4 := by
    have hk : 0 ≤ (k N : ℝ) := by positivity
    nlinarith [Real.exp_pos 1]
  have hlog : 0 < Real.log (3 * (N : ℝ)) := by
    apply Real.log_pos
    have hN1 : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
    nlinarith
  have hmain : (Real.exp 1 - 1) * N ≤ (k N : ℝ) + 4 := by
    by_contra! hle
    have hnonpos : (k N : ℝ) - (Real.exp 1 - 1) * N + 4 ≤ 0 := by linarith
    linarith
  have hδsmall : δ * ((Real.exp 1 - 1) * N + C + 4) <
      (Real.exp 1 - 1) * N := by
    have hNpos : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hC : 0 ≤ C + 4 := by
      have : 0 ≤ (k N : ℝ) - (Real.exp 1 - 1) * N + 4 := by linarith
      linarith
    have hexppos : 0 < Real.exp 1 - 1 := by
      have : 1 < Real.exp 1 := Real.one_lt_exp (by norm_num)
      linarith
    have hbase : 0 < (Real.exp 1 - 1) * N := mul_pos hexppos hNpos
    by_cases hδge : 1 ≤ δ
    · have hδN : N ≤ δ * N := by
        have := mul_le_mul_of_nonneg_right hδge (by positivity : 0 ≤ (N : ℝ))
        simpa [mul_comm] using this
      have hδbase : (Real.exp 1 - 1) * N ≤
          δ * ((Real.exp 1 - 1) * N) := by
        have := mul_le_mul_of_nonneg_left hδge hbase.le
        simpa [mul_assoc, mul_comm, mul_left_comm] using this
      have hδC : 0 ≤ δ * (C + 4) := mul_nonneg hδge.trans' hδpos.le hC
      nlinarith
    · have hδlt : δ < 1 := by omega
      have hδbase : δ * ((Real.exp 1 - 1) * N) < (Real.exp 1 - 1) * N := by
        have := mul_lt_mul_of_pos_right hδlt hbase
        simpa [mul_assoc, mul_comm, mul_left_comm] using this
      have hδC : δ * (C + 4) < C + 4 := by
        have hCpos : 0 < C + 4 := by
          have : 0 < (k N : ℝ) - (Real.exp 1 - 1) * N + 4 := hpos
          have hk : 0 ≤ (k N : ℝ) := by positivity
          nlinarith [Real.exp_pos 1]
        have := mul_lt_mul_of_pos_right hδlt hCpos
        simpa using this
      nlinarith
  have hlogN : Real.log (3 * (
