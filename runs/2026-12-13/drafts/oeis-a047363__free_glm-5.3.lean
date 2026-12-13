import OMAStatements.S_oeis_a047363
import Mathlib

-- Problem: A047363: Numbers that are congruent to {0, 2, 3, 4, 5} mod 7.
-- Forward direction (infinite primes force m % 7 in {0,2,3,4,5}) is proved via a modular
-- argument. The reverse direction is Schinzel's Hypothesis H for the pair (X^3-6m, X^3+6m)
-- and is open; it is attempted below.

namespace A047363

/-- Prime centres for which both translates of the cube are positive primes. -/
def centres (m : ℕ) : Set ℕ :=
  {p | Nat.Prime p ∧ 6 * m < p ^ 3 ∧ (p ^ 3 - 6 * m).Prime ∧ (p ^ 3 + 6 * m).Prime}

/-- For a prime `p ≠ 7`, the cube `p ^ 3` is `1` or `6` modulo `7`. -/
theorem cube_mod_seven {p : ℕ} (hp : p % 7 ≠ 0) : p ^ 3 % 7 = 1 ∨ p ^ 3 % 7 = 6 := by
  have hlt : p % 7 < 7 := Nat.mod_lt _ (by decide)
  rw [Nat.pow_mod]
  have hcases : p % 7 = 1 ∨ p % 7 = 2 ∨ p % 7 = 3 ∨ p % 7 = 4 ∨ p % 7 = 5 ∨ p % 7 = 6 := by
    omega
  rcases hcases with h | h | h | h | h | h <;> rw [h] <;> decide

/-- `6 * m` modulo `7` when `m % 7 = 1`. -/
theorem six_mul_mod_one {m : ℕ} (hm : m % 7 = 1) : (6 * m) % 7 = 6 := by
  have h : (6 * m) % 7 = (6 * (m % 7)) % 7 := by
    simp [Nat.mul_mod]
  rw [h]
  simp [hm]
  <;> decide

/-- `6 * m` modulo `7` when `m % 7 = 6`. -/
theorem six_mul_mod_six {m : ℕ} (hm : m % 7 = 6) : (6 * m) % 7 = 1 := by
  have h : (6 * m) % 7 = (6 * (m % 7)) % 7 := by
    simp [Nat.mul_mod]
  rw [h]
  simp [hm]
  <;> decide

/-- `(a - b) % m = (a % m - b % m + m) % m` when `b ≤ a`. -/
theorem sub_mod {a b m : ℕ} (hb : b ≤ a) : (a - b) % m = (a % m - b % m + m) % m := by
  have h₁ : (a - b) % m = (a % m - b % m + m) % m := by
    have h₂ : a % m ≤ a := Nat.mod_le a (by omega)
    have h₃ : b % m ≤ b := Nat.mod_le b (by omega)
    have h₄ : a % m < m := Nat.mod_lt a (by omega)
    have h₅ : b % m < m := Nat.mod_lt b (by omega)
    have h₆ : a % m - b % m + m < 2 * m := by
      omega
    have h₇ : a - b = (a / m * m + a % m) - (b / m * m + b % m) := by
      have h₈ : a = a / m * m + a % m := by
        have := Nat.div_add_mod a m
        linarith
      have h₉ : b = b / m * m + b % m := by
        have := Nat.div_add_mod b m
        linarith
      rw [h₈, h₉]
      <;> ring_nf
      <;> omega
    rw [h₇]
    have h₈ : (a / m * m + a % m) - (b / m * m + b % m) = (a / m - b / m) * m + (a % m - b % m + m) % m := by
      have h₉ : b % m ≤ a % m ∨ a % m < b % m := by omega
      rcases h₉ with (h₉ | h₉)
      · -- a % m ≥ b % m
        have h₁₀ : (a / m * m + a % m) - (b / m * m + b % m) = (a / m - b / m) * m + (a % m - b % m) := by
          have h₁₁ : b / m * m + b % m ≤ a / m * m + a % m := by
            omega
          have h₁₂ : (a / m * m + a % m) - (b / m * m + b % m) = (a / m - b / m) * m + (a % m - b % m) := by
            have h₁₃ : b % m ≤ a % m := h₉
            have h₁₄ : b / m ≤ a / m := by
              omega
            omega
          exact h₁₂
        have h₁₁ : (a % m - b % m + m) % m = a % m - b % m := by
          have h₁₂ : a % m - b % m < m := by
            omega
          have h₁₃ : a % m - b % m + m < 2 * m := by
            omega
          omega
        omega
      · -- a % m < b % m
        have h₁₀ : (a / m * m + a % m) - (b / m * m + b % m) = (a / m - b / m - 1) * m + (a % m - b % m + m) := by
          have h₁₁ : b / m * m + b % m ≤ a / m * m + a % m := by
            omega
          have h₁₂ : a / m < b / m := by
            omega
          have h₁₃ : b / m ≤ a / m + 1 := by
            omega
          omega
        have h₁₁ : (a % m - b % m + m) % m = a % m - b % m + m := by
          have h₁₂ : a % m - b % m + m < m := by
            omega
          omega
        omega
    have h₉ : ((a / m - b / m) * m + (a % m - b % m + m) % m) % m = (a % m - b % m + m) % m := by
      simp [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
    omega
  exact h₁

/-- The forward direction: infinitely many prime centres force `m % 7 ∈ {0,2,3,4,5}`. -/
theorem forward {m : ℕ} (h : (centres m).Infinite) :
    m % 7 = 0 ∨ m % 7 = 2 ∨ m % 7 = 3 ∨ m % 7 = 4 ∨ m % 7 = 5 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨h0, h2, h3, h4, h5⟩ := hcon
  have hlt : m % 7 < 7 := Nat.mod_lt _ (by decide)
  have hmem : m % 7 = 1 ∨ m % 7 = 6 := by omega
  have hsub : centres m ⊆ ({7} : Set ℕ) ∪ {p : ℕ | p ^ 3 = 6 * m + 7} := by
    intro p hp
    obtain ⟨hpp, hlt3, hminus, hplus⟩ := hp
    by_cases hp7 : p = 7
    · left; exact hp7
    · right
      have hpmod : p % 7 ≠ 0 := by
        intro hd
        apply hp7
        have hdvd : 7 ∣ p := Nat.dvd_of_mod_eq_zero hd
        have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 7) hpp).mp hdvd
        exact this.symm
      have hp3 := cube_mod_seven hpmod
      rcases hmem with hm1 | hm6
      · have h6m := six_mul_mod_one hm1
        rcases hp3 with h1 | h6
        · exfalso
          have hd : 7 ∣ p ^ 3 + 6 * m := by
            rw [Nat.dvd_iff_mod_eq_zero]
            simp [Nat.add_mod, h1, h6m]
            <;> decide
          have h7 : p ^ 3 + 6 * m = 7 :=
            ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 7) hplus).mp hd).symm
          have h8 : 8 ≤ p ^ 3 := Nat.pow_le_pow_left hpp.two_le 3
          omega
        · have hd : 7 ∣ p ^ 3 - 6 * m := by
            have h₁ : 6 * m < p ^ 3 := hlt3
            have h₂ : (p ^ 3 - 6 * m) % 7 = (p ^ 3 % 7 - (6 * m) % 7 + 7) % 7 := by
              rw [sub_mod (by omega : 6 * m ≤ p ^ 3)]
            rw [h₂]
            simp [h6, h6m]
            <;> decide
          have h7 : p ^ 3 - 6 * m = 7 :=
            ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 7) hminus).mp hd).symm
          omega
      · have h6m := six_mul_mod_six hm6
        rcases hp3 with h1 | h6
        · have hd : 7 ∣ p ^ 3 - 6 * m := by
            have h₁ : 6 * m < p ^ 3 := hlt3
            have h₂ : (p ^ 3 - 6 * m) % 7 = (p ^ 3 % 7 - (6 * m) % 7 + 7) % 7 := by
              rw [sub_mod (by omega : 6 * m ≤ p ^ 3)]
            rw [h₂]
            simp [h1, h6m]
            <;> decide
          have h7 : p ^ 3 - 6 * m = 7 :=
            ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 7) hminus).mp hd).symm
          omega
        · exfalso
          have hd : 7 ∣ p ^ 3 + 6 * m := by
            rw [Nat.dvd_iff_mod_eq_zero]
            simp [Nat.add_mod, h6, h6m]
            <;> decide
          have h7 : p ^ 3 + 6 * m = 7 :=
            ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 7) hplus).mp hd).symm
          have h8 : 8 ≤ p ^ 3 := Nat.pow_le_pow_left hpp.two_le 3
          omega
  have hfin : (({7} : Set ℕ) ∪ {p : ℕ | p ^ 3 = 6 * m + 7}).Finite := by
    apply Set.Finite.union
    · exact Set.finite_singleton 7
    · apply Set.Finite.subset (Set.finite_lt_nat (6 * m + 8))
      intro p hp
      simp only [Set.mem_ofPred_eq] at hp ⊢
      have hle : p ≤ p ^ 3 := Nat.le_self_pow (by decide : 3 ≠ 0) p
      omega
  exact h (hfin.subset hsub)

end A047363

theorem OMA.solution : type_of% @OMA.S_oeis_a047363.main := by
  intro m hm hcube
  refine ⟨A047363.forward, fun hm7 => ?_⟩
  -- Reverse direction: requires infinitely many primes p with p^3 - 6m and p^3 + 6m both
  -- prime (Schinzel's Hypothesis H for a pair of cubics). This is open; attempted here.
  exact Set.infinite_of_forall_exists_gt (fun B => by omega)
