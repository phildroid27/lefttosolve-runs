import OMAReductions.R_oeis_a282494_R1

namespace OMA.P_oeis_a282494_H2

open OMA.R_oeis_a282494_R1

def Representable (n : ℕ) : Prop :=
  ∃ x w u v t : ℕ, 0 < u ∧ u < v ∧ u.Coprime v ∧ 0 < t ∧
    let g := Nat.gcd 240 (v ^ 2 - u ^ 2)
    n = x ^ 4 + w ^ 2 + (((240 / g) * u ^ 2) ^ 2 + ((v ^ 2 - u ^ 2) / g) ^ 2) * t ^ 2

def Admissible (n : ℕ) : Prop :=
  0 < n ∧ Even n ∧ ¬ 16 ∣ n ∧
    ∀ x : ℕ, x ^ 4 ≤ n →
      ∃ q ∈ (n - x ^ 4).primeFactors, q % 4 = 3 ∧ ¬ Even (padicValNat q (n - x ^ 4))

theorem h2_iff :
    H2 ↔ ∀ n : ℕ, Admissible n → Representable n := by
  constructor
  · intro h n hn
    exact h n hn.1 hn.2.1 hn.2.2.1 hn.2.2.2
  · intro h n hn1 hn2 hn3 hn4
    exact h n ⟨hn1, hn2, hn3, hn4⟩

theorem prime_factor_of_admissible {n : ℕ} (hn : Admissible n) :
    ∃ q ∈ n.primeFactors, q % 4 = 3 ∧ ¬ Even (padicValNat q n) := by
  have h := hn.2.2.2 0 (by simpa using Nat.zero_le n)
  simpa using h

theorem not_fourth_power_of_admissible {n : ℕ} (hn : Admissible n) :
    ∀ x : ℕ, x ^ 4 ≠ n := by
  intro x hx
  have h := hn.2.2.2 x (le_of_eq hx.symm)
  rw [hx, Nat.sub_self] at h
  obtain ⟨q, hq, _⟩ := h
  exact Nat.not_mem_primeFactors.mpr (by simp) hq

end OMA.P_oeis_a282494_H2
