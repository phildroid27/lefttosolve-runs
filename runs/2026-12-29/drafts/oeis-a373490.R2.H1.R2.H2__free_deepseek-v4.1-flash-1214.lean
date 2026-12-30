import OMAReductions.R_oeis_a373490_R2_H1_R2
import Mathlib

open OMA.R_oeis_a373490_R2_H1_R2 Finset OMA.S_oeis_a373490

theorem OMA.solution : OMA.R_oeis_a373490_R2_H1_R2.H2 := by
  unfold OMA.R_oeis_a373490_R2_H1_R2.H2
  intro k p e M hk hsq heven hcard hp hmax hp13 hprim hM he heodd hke hkplog hkader hineq
  by_contra hne
  have heq : ader k = e * plog k := not_ne_iff.mp hne
  have h2k : 2 ∣ k := by
    exact Nat.dvd_of_mod_eq_zero (Nat.even_iff.mp heven)
  have h2 : 2 ∈ k.primeFactors := by
    refine Nat.mem_primeFactors.mpr ⟨by norm_num, h2k, ?_⟩
    intro h
    have hk0 : k = 0 := Nat.eq_zero_of_dvd_of_pos h (by omega)
    omega
  have h3 : 3 ∉ k.primeFactors := by
    intro h3
    have h3k : 3 ∣ k := (Nat.mem_primeFactors.mp h3).2.1
    have h3plog : 3 ∣ plog k := by
      unfold plog
      sorry
    have hnot : ¬ k.Coprime (plog k) := by
      rw [Nat.coprime_iff_gcd_eq_one]
      exact Nat.gcd_eq_right_iff_dvd.mpr h3plog
    exact hnot hkplog
  sorry
