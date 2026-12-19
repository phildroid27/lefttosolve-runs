import FormalConjectures.Wikipedia.CramerConjecture
import Mathlib

/-!
Finite verification of the numerical Cramér inequality `primeGap n < (log p_n)^2`
on the decidable range `4 ≤ n < 50`.

Method: `2.7182818286 < exp 1`, so `2.7182818286 ^ k < p ^ 4` implies `k / 4 < log p`;
and `16 * (q - p) ≤ k ^ 2` gives `q - p ≤ (k/4)^2 < (log p)^2`. Each index is discharged
by an explicit witness pair `(k)`, checked by `norm_num`.
-/

namespace OMA

def L : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73,
  79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179,
  181, 191, 193, 197, 199, 211, 223, 227, 229, 233]

lemma table : ∀ i < 51, Nat.Prime (L.getD i 0) ∧ Nat.count Nat.Prime (L.getD i 0) = i := by
  decide +kernel

lemma nth_eq (i : ℕ) (hi : i < 51) : Nat.nth Nat.Prime i = L.getD i 0 := by
  obtain ⟨h1, h2⟩ := table i hi
  have := Nat.nth_count h1
  rw [h2] at this
  exact this

lemma log_gt (p k : ℕ) (hp : 0 < p) (hk : 0 < k)
    (he : (2.7182818286 : ℝ) ^ k < (p : ℝ) ^ 4) : (k : ℝ) / 4 < Real.log p := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  rw [Real.lt_log_iff_exp_lt hp0]
  have h4 : Real.exp ((k : ℝ) / 4) ^ 4 < (p : ℝ) ^ 4 := by
    calc Real.exp ((k : ℝ) / 4) ^ 4 = Real.exp 1 ^ k := by
          rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; push_cast; ring
      _ < (2.7182818286 : ℝ) ^ k :=
          pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos 1).le (by omega)
      _ < (p : ℝ) ^ 4 := he
  exact lt_of_pow_lt_pow_left₀ 4 hp0.le h4

lemma key {n : ℕ} (p q k : ℕ) (hpq : p < q ∧ 0 < p ∧ 0 < k) (hk : (q - p) * 16 ≤ k ^ 2)
    (he : (2.7182818286 : ℝ) ^ k < (p : ℝ) ^ 4)
    (hn : Nat.nth Nat.Prime n = p) (hn1 : Nat.nth Nat.Prime (n + 1) = q) :
    CramerConjecture.cramerRatio n < 1 := by
  obtain ⟨hpq, hp, hk0⟩ := hpq
  have hlog := log_gt p k hp hk0 he
  have hk4 : (0 : ℝ) ≤ (k : ℝ) / 4 := by positivity
  have hsq : ((k : ℝ) / 4) ^ 2 < Real.log p ^ 2 := pow_lt_pow_left₀ hlog hk4 (by norm_num)
  have hgap : ((q - p : ℕ) : ℝ) ≤ ((k : ℝ) / 4) ^ 2 := by
    have : (((q - p) * 16 : ℕ) : ℝ) ≤ ((k ^ 2 : ℕ) : ℝ) := by exact_mod_cast hk
    push_cast at this ⊢
    nlinarith
  have hpos : 0 < Real.log p ^ 2 := lt_of_le_of_lt (by positivity) hsq
  unfold CramerConjecture.cramerRatio primeGap
  rw [hn, hn1, div_lt_one hpos]
  exact lt_of_le_of_lt hgap hsq

lemma finite_range : ∀ n : ℕ, 4 ≤ n → n < 50 → CramerConjecture.cramerRatio n < 1 := by
  intro n hn4 hn50
  have e0 := nth_eq n (by omega)
  have e1 := nth_eq (n + 1) (by omega)
  interval_cases n
  · exact key 11 13 6 (by norm_num) (by norm_num) (by norm_num) e0 e1
  · exact key 13 17 8 (by norm_num) (by norm_num) (by norm_num) e0 e1
  · exact key 17 19 6 (by norm_num) (by norm_num) (by norm_num) e0 e1
  · exact key 19 23 8 (by norm_num) (by norm_num) (by norm_num) e0 e1
  · exact key 23 29 10 (by norm_num) (by norm_num) (by norm_num) e0 e1
  · exact key 29 31 6 (by norm_num) (by norm_num) (by norm_num) e0 e1
  · exact key 31 37 10 (by norm_num) (by norm_num) (by norm_num) e0 e1
  · exact key 37 41 8 (by norm_num) (by norm_num) (by norm_num) e0 e1
  · exact key 41 43 6 (by norm_num) (by norm_num) (by norm_num) e0 e1
  · exact key 43 47 8 (by norm_num) (by norm_num) (by norm_num) e0 e1
  · exact key 47 53 10 (by norm_num) (by norm_num) (by norm_num) e0 e1
  · exact key 53 59 10 (by norm_num) (by norm_num) (by norm_num) e0 e1
  · exact key 59 61 6 (by norm_num) (by norm_num) (by norm_num) e0 e1
  · exact key 61 67 10 (by norm_num) (by norm_num) (by norm_num) e0 e1
  · exact key 67 71 8 (by norm_num) (by norm_num) (by norm_num) e0 e1
  · exact key 71 73 6 (by norm_num) (by norm_num) (by norm_num) e0 e1
  · exact key 73 79 10 (by norm_num) (by norm_num) (by norm_num) e0 e1
  · exact key 79 83 8 (by norm_num) (by norm_num) (by norm_num) e0 e1
  · exact key 83 89 10 (by norm_num) (by norm_num) (by norm_num) e0 e1
  · exact key 89 97 12 (by norm_num) (by norm_num) (by norm_num) e0 e1
  · exact key 97 101 8 (by norm_num) (by norm_num) (by norm_num) e0 e1
  · exact key 101 103 6 (by norm_num) (by norm_num) (by norm_num) e0 e1
  · exact key 103 107 8 (by norm_num) (by norm_num) (by norm_num) e0 e1
  · exact key 107 109 6 (by norm_num) (by norm_num) (by norm_num) e0 e1
  · exact key 109 113 8 (by norm_num) (by norm_num) (by norm_num) e0 e1
  · exact key 113 127 15 (by norm_num) (by norm_num) (by norm_num) e0 e1
  · exact key 127 131 8 (by norm_num) (by norm_num) (by norm_num) e0 e1
  · exact key 131 137 10 (by norm_num) (by norm_num) (by norm_num) e0 e1
  · exact key 137 139 6 (by norm_num) (by norm_num) (by norm_num) e0 e1
  · exact key 139 149 13 (by norm_num) (by norm_num) (by norm_num) e0 e1
  · exact key 149 151 6 (by norm_num) (by norm_num) (by norm_num) e0 e1
  · exact key 151 157 10 (by norm_num) (by norm_num) (by norm_num) e0 e1
  · exact key 157 163 10 (by norm_num) (by norm_num) (by norm_num) e0 e1
  · exact key 163 167 8 (by norm_num) (by norm_num) (by norm_num) e0 e1
  · exact key 167 173 10 (by norm_num) (by norm_num) (by norm_num) e0 e1
  · exact key 173 179 10 (by norm_num) (by norm_num) (by norm_num) e0 e1
  · exact key 179 181 6 (by norm_num) (by norm_num) (by norm_num) e0 e1
  · exact key 181 191 13 (by norm_num) (by norm_num) (by norm_num) e0 e1
  · exact key 191 193 6 (by norm_num) (by norm_num) (by norm_num) e0 e1
  · exact key 193 197 8 (by norm_num) (by norm_num) (by norm_num) e0 e1
  · exact key 197 199 6 (by norm_num) (by norm_num) (by norm_num) e0 e1
  · exact key 199 211 14 (by norm_num) (by norm_num) (by norm_num) e0 e1
  · exact key 211 223 14 (by norm_num) (by norm_num) (by norm_num) e0 e1
  · exact key 223 227 8 (by norm_num) (by norm_num) (by norm_num) e0 e1
  · exact key 227 229 6 (by norm_num) (by norm_num) (by norm_num) e0 e1
  · exact key 229 233 8 (by norm_num) (by norm_num) (by norm_num) e0 e1

end OMA
