import OMAStatements.S_oeis_a233654
import Mathlib

namespace OMA.A233654Proof

private lemma sigma_eq_sum_divisors (k : ℕ) :
    (∑ d ∈ k.divisors, d) = ArithmeticFunction.sigma 1 k := by
  rw [ArithmeticFunction.sigma_one_apply]

private lemma sigma_ge_succ {k : ℕ} (hk : 2 ≤ k) :
    k + 1 ≤ ∑ d ∈ k.divisors, d := by
  have h1 : k ∈ k.divisors := Nat.mem_divisors.mpr ⟨dvd_refl k, by omega⟩
  have h2 : 1 ∈ k.divisors := Nat.mem_divisors.mpr ⟨one_dvd k, by omega⟩
  have hne : (1 : ℕ) ≠ k := by omega
  have hsub : ({1, k} : Finset ℕ) ⊆ k.divisors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact h2
    · exact h1
  have hsum : ∑ d ∈ ({1, k} : Finset ℕ), d = 1 + k := by
    rw [Finset.sum_pair hne]
  calc k + 1 = ∑ d ∈ ({1, k} : Finset ℕ), d := by omega
    _ ≤ ∑ d ∈ k.divisors, d := Finset.sum_le_sum_of_subset hsub

private lemma sigma_le_sq {k : ℕ} (hk : 1 ≤ k) :
    ∑ d ∈ k.divisors, d ≤ k ^ 2 := by
  have hcard : k.divisors.card ≤ k := by
    have hsub : k.divisors ⊆ Finset.range (k + 1) := by
      intro d hd
      rw [Finset.mem_range]
      exact Nat.lt_succ_of_le (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hd))
    calc k.divisors.card ≤ (Finset.range (k + 1)).card := Finset.card_le_card hsub
      _ = k + 1 := Finset.card_range (k + 1)
      _ ≤ k + k := by omega
      _ = 2 * k := by ring
  have hle : ∀ d ∈ k.divisors, d ≤ k := fun d hd => Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hd)
  calc ∑ d ∈ k.divisors, d ≤ ∑ _d ∈ k.divisors, k := Finset.sum_le_sum hle
    _ = k.divisors.card * k := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ k * k := Nat.mul_le_mul_right k hcard
    _ = k ^ 2 := by ring

private lemma shifted_composite (L s : ℕ) (hL : 2 ≤ L) (hs : 0 < s) (hdiv : s ∣ L) :
    ¬ (4 * L ^ 2 - s).Prime := by
  have hsL : s ≤ L := Nat.le_of_dvd (by omega) hdiv
  have hbig : L < 4 * L ^ 2 - s := by nlinarith
  intro hp
  by_cases h1 : s = 1
  · subst s
    have heq : 4 * L ^ 2 - 1 = (2 * L - 1) * (2 * L + 1) := by
      have he : 2 * L - 1 + 1 = 2 * L := by omega
      nlinarith
    rw [heq] at hp
    have hd : 2 * L - 1 ∣ (2 * L - 1) * (2 * L + 1) := dvd_mul_right _ _
    rcases (Nat.dvd_prime hp).mp hd with h | h
    · omega
    · nlinarith
  · have hd : s ∣ 4 * L ^ 2 - s := by
      apply Nat.dvd_sub
      · exact dvd_mul_of_dvd_right (dvd_pow hdiv (by decide : (2 : ℕ) ≠ 0)) _
      · exact dvd_refl s
    rcases (Nat.dvd_prime hp).mp hd with h | h
    · exact h1 h
    · omega

private lemma bounded_witnesses_fail (K : ℕ) (hK : 2 ≤ K) :
    ∃ n : ℕ, K < n ∧ ∀ p k : ℕ, p.Prime → p < 2 * n →
      0 < k → 2 * n - p = ∑ d ∈ k.divisors, d → K < k := by
  let L := (K ^ 2).factorial
  have hKsq : 2 ≤ K ^ 2 := by nlinarith
  have hL : 2 ≤ L := by simpa [L] using Nat.factorial_le hKsq
  have hKL : K ≤ L := Nat.le_of_dvd (by omega)
    (Nat.dvd_factorial (by omega) (by nlinarith : K ≤ K ^ 2))
  refine ⟨2 * L ^ 2, by nlinarith, ?_⟩
  intro p k hp hplt hk heq
  by_contra hle
  have hkK : k ≤ K := by omega
  have hsigpos : 0 < ∑ d ∈ k.divisors, d := by
    have : 1 ∈ k.divisors := Nat.mem_divisors.mpr ⟨one_dvd k, by omega⟩
    exact Finset.sum_pos' (fun d _ => Nat.zero_le d) ⟨1, this, by omega⟩
  have hsigle : ∑ d ∈ k.divisors, d ≤ k ^ 2 := sigma_le_sq (by omega)
  have hsigK : ∑ d ∈ k.divisors, d ≤ K ^ 2 := by
    calc ∑ d ∈ k.divisors, d ≤ k ^ 2 := hsigle
      _ ≤ K ^ 2 := Nat.pow_le_pow_left hkK 2
  have hdiv : (∑ d ∈ k.divisors, d) ∣ L :=
    Nat.dvd_factorial hsigpos (by omega)
  have hcomp := shifted_composite L (∑ d ∈ k.divisors, d) hL hsigpos hdiv
  have he : p = 4 * L ^ 2 - ∑ d ∈ k.divisors, d := by omega
  exact hcomp (he ▸ hp)

end OMA.A233654Proof
