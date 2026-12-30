import OMAReductions.R_oeis_a321576_R2

open OMA.R_oeis_a321576_R2 OMA.S_oeis_a321576

theorem OMA.solution : OMA.R_oeis_a321576_R2.H2 := by
  unfold OMA.R_oeis_a321576_R2.H2
  intro p q hp hq hpq hp_mod hq_mod
  have hp2 : 2 ≤ p := hp.two_le
  have hq2 : 2 ≤ q := hq.two_le
  have hmod_two : 2 < p * q := by nlinarith
  have hp_pow : 1 ≤ 2 ^ p := Nat.one_le_pow p 2 (by omega)
  have hq_pow : 1 ≤ 2 ^ q := Nat.one_le_pow q 2 (by omega)
  have hp_mod' : (2 ^ p : ℕ) ≡ 2 [MOD p * q] := by
    unfold Nat.ModEq at hp_mod ⊢
    have hadd := congrArg (fun n : ℕ => n + 1) hp_mod
    have hsub : 2 ^ p - 1 + 1 = 2 ^ p := Nat.sub_add_cancel hp_pow
    have hmod : (2 ^ p - 1) % (p * q) + 1 = 2 ^ p % (p * q) := by
      rw [← Nat.add_mod, Nat.mod_add_div (2 ^ p - 1) (p * q), hsub]
      simp [Nat.add_mod, Nat.mod_mod]
    rw [hmod] at hadd
    have htwo : 2 % (p * q) = 2 := Nat.mod_eq_of_lt hmod_two
    omega
  have hq_mod' : (2 ^ q : ℕ) ≡ 2 [MOD p * q] := by
    unfold Nat.ModEq at hq_mod ⊢
    have hadd := congrArg (fun n : ℕ => n + 1) hq_mod
    have hsub : 2 ^ q - 1 + 1 = 2 ^ q := Nat.sub_add_cancel hq_pow
    have hmod : (2 ^ q - 1) % (p * q) + 1 = 2 ^ q % (p * q) := by
      rw [← Nat.add_mod, Nat.mod_add_div (2 ^ q - 1) (p * q), hsub]
      simp [Nat.add_mod, Nat.mod_mod]
    rw [hmod] at hadd
    have htwo : 2 % (p * q) = 2 := Nat.mod_eq_of_lt hmod_two
    omega
  have htotal : (2 ^ (p * q) : ℕ) ≡ 2 [MOD p * q] := by
    rw [pow_mul]
    exact (Nat.ModEq.pow q hp_mod').trans hq_mod'
  have hN : (2 ^ (p * q) - 1 : ℕ) ≡ 1 [MOD p * q] := by
    unfold Nat.ModEq at htotal ⊢
    have hadd := congrArg (fun n : ℕ => n + 1) htotal
    have hsub : 2 ^ (p * q) - 1 + 1 = 2 ^ (p * q) :=
      Nat.sub_add_cancel (Nat.one_le_pow (p * q) 2 (by omega))
    have hmod : (2 ^ (p * q) - 1) % (p * q) + 1 = 2 ^ (p * q) % (p * q) := by
      rw [← Nat.add_mod, Nat.mod_add_div (2 ^ (p * q) - 1) (p * q), hsub]
      simp [Nat.add_mod, Nat.mod_mod]
    rw [hmod] at hadd
    have htwo : 2 % (p * q) = 2 := Nat.mod_eq_of_lt hmod_two
    omega
  refine ⟨2 ^ (p * q) - 1, dvd_refl _, ?_⟩
  intro h
  unfold Nat.ModEq at h hN
  omega
