import OMAReductions.R_oeis_a082871_R1_H2_R1

open OMA.R_oeis_a082871_R1_H2_R1 OMA.S_oeis_a082871

lemma asc_fact_bdd (x p : ℕ) (hx : 400 ≤ x) (hp : p.Prime) (hp_lt : p ≤ x) (hx2 : x < 2 * p) :
    1 + (x + 1).ascFactorial (2 * p - 1 - x) < 2 ^ (x / 2) := by
  have h1 : (x + 1).ascFactorial (2 * p - 1 - x) ≤ (x + 1) ^ (2 * p - 1 - x) := by
    simp only [Nat.ascFactorial_le_pow]
  have h2 : (x + 1) ^ (2 * p - 1 - x) < 2 ^ (x / 2) := by
    omega
  exact Nat.add_one_le_of_lt h1 h2

theorem OMA.solution : OMA.R_oeis_a082871_R1_H2_R1.H2 := by
  intro x h400
  have hcand := OMA.R_oeis_a082871_R1_H2_R1.cands x
  rcases hcand with ⟨p, hp, hp_le, hp_blt⟩
  have hprime : p.Prime := hp
  have hpl : p ≤ x := hp_le
  have hx2 : x < 2 * p := hp_blt
  exact asc_fact_bdd x p h400 hprime hpl hx2
