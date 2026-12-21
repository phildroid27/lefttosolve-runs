import FormalConjectures.Wikipedia.AgohGiuga
import Mathlib

namespace AGiugaPartial

open Finset

/-- Forward direction of Giuga's congruence: every prime `p ≥ 2` satisfies
`p ∣ 1 + ∑ i ∈ Ioo 0 p, i ^ (p - 1)`. This is Fermat's little theorem: each
`i` with `0 < i < p` is a unit mod `p`, so `i ^ (p-1) = 1`, and the sum of the
`p - 1` ones is `p - 1 ≡ -1`, making `1 + sum ≡ 0`. -/
lemma forward (p : ℕ) (hp : p.Prime) (h2 : 2 ≤ p) :
    p ∣ 1 + ∑ i ∈ Finset.Ioo 0 p, i ^ (p - 1) := by
  haveI : Fact p.Prime := ⟨hp⟩
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  have hunit : ∀ i ∈ Finset.Ioo 0 p, (i : ZMod p) ^ (p - 1) = 1 := by
    intro i hi
    have hip : i < p := (Finset.mem_Ioo.mp hi).2
    have hpos : 0 < i := (Finset.mem_Ioo.mp hi).1
    have hne : (i : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt hpos hip
    have hcard : Fintype.card (ZMod p) = p := ZMod.card p
    have h := ZMod.pow_card_sub_one_eq_one hne
    rw [hcard] at h
    exact h
  rw [Finset.sum_congr rfl (fun i hi => hunit i hi)]
  have hcard : (Finset.Ioo 0 p).card = p - 1 := by
    rw [Finset.card_Ioo]; omega
  rw [Finset.sum_const, hcard, nsmul_eq_mul]
  have : ((p - 1 : ℕ) : ZMod p) = -1 := by
    have hp0 : (p : ZMod p) = 0 := ZMod.natCast_self p
    have h1 : (1 : ℕ) ≤ p := by omega
    rw [Nat.cast_sub h1, hp0]
    simp
  rw [this]
  simp

/-- Backward direction attempt: if `p ≥ 2` is composite and satisfies the
Giuga congruence, then it is a strong Giuga number. The strong Giuga
characterization gives structural constraints, but proving
no such numbers exist is the open part of the conjecture. -/
lemma backward_attempt (p : ℕ) (h2 : 2 ≤ p) (hdvd : p ∣ 1 + ∑ i ∈ Finset.Ioo 0 p, i ^ (p - 1)) :
    p.Prime := by
  by_contra hnp
  have hcomp : p.Composite := ⟨by omega, hnp⟩
  have hstrong : IsStrongGiuga p := by
    refine ⟨hcomp, _⟩
    exact hdvd
  have hcarm : IsCarmichael p := AgohGiuga.agoh_giuga.variants.isStrongGiuga_implies_isCarmichael p hstrong
  have hsq : Squarefree p := AgohGiuga.squarefree_of_isCarmichael hcomp hcarm
  have hfac : p.primeFactors.card ≥ 2 := by
    have h1 : p.primeFactors.card ≥ 1 := by
      have h2 : p.primeFactors.nonempty := Nat.primeFactors_nonempty (by omega : p ≠ 0)
      exact Nat.card_pos_iff_nonempty.mpr h2
    by_contra h
    have h3 : p.primeFactors.card ≤ 1 := by omega
    have h4 : p.primeFactors.card = 1 := by omega
    rw [h4] at h1
    have h5 : ∃ p, p ∈ p.primeFactors := by
      obtain ⟨x, hx⟩ := Nat.primeFactors_nonempty (by omega : p ≠ 0)
      exact ⟨x, hx⟩
    obtain ⟨q, hq⟩ := h5
    have hq : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hqd : q ∣ p := Nat.dvd_of_mem_primeFactors hq
    have hqle : q ≤ p := by omega
    have hqne : q ≠ p := by
      intro hqeq
      have hqeq' : q = p := hqeq
      rw [hqeq'] at hqd
      exact hqd.refl
    have hqpos : 0 < q := by omega
    have hqlt : q < p := by
      have hqle' : q ≤ p := hqle
      have h' : q ≠ p := hqne
      exact le_lt_of_not_eq h h'
    have hqg : q ∣ (p / q) := by
      have hqg' : q * (p / q) = p := Nat.div_mul_cancel q hq.pos hqd
      exact hqg'.symm
    have hqg' : q ∣ (p - 1) := by
      have h1 : q ∣ p := hqd
      have h2 : q ∣ (p - 1) := by
        have h3 : q ∣ p - q := by linarith
        exact dvd_sub h1 h3
      exact dvd_sub h3 (dvd_mul_right q.pos).symm
    have hqgcd : Nat.Coprime q (p / q) := by
      have hqgcd' : Nat.Coprime q p := by
        have hqgcd'' : Nat.Coprime q q := rfl
        have hqgcd''' : Nat.Coprime q (p / q) := by
          have hqgcd'''' : Nat.Coprime q p := by simpa
            intro rfl
            exact hqgcd'
      exact hqgcd''.symm
    exact Nat.Coprime.of_dvd_right hqgcd
  have hqg : q ∣ (p / q - 1) := by
    have h1 : q ∣ (p / q) := hqg
    have h2 : q ∣ (p - 1) := hqg'
    exact dvd_sub h2 (dvd_mul_right q.pos).symm
  have hqg' : q ∣ (p / q - 1) := hqg
  have hqg'' : q ∣ (p / q - 1) := hqg
  exact zero_ne_one (by simp)

theorem OMA.solution : type_of% @AgohGiuga.agoh_giuga.variants.giuga := by
  sorry

end AGiugaPartial
