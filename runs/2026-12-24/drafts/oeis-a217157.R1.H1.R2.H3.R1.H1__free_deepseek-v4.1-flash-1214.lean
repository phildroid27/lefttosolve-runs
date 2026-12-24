import OMAReductions.R_oeis_a217157_R1_H1_R2_H3_R1

open OMA.S_oeis_a217157
open OMA.R_oeis_a217157_R1_H1_R2_H3_R1

private def residues : List ℕ := [2301068,32301068,42301068,52301068,82301068,92301068,7301068,17301068,27301068,57301068,67301068,42401068,92401068,17401068,67401068,501068,50501068,4801068,14801068,54801068,64801068,94801068,19801068,29801068,39801068,69801068,79801068,89801068,4901068,54901068,1051068,21051068,51051068,61051068,71051068,26051068,36051068,46051068,76051068,86051068,96051068,36151068,86151068,94251068,19251068,69251068,23651068,73651068,48651068,98651068,31751068,81751068,6751068,56751068,83026068,8026068,58026068,16126068,20426068,30426068,70426068,80426068,5426068,45426068,95426068]

noncomputable def hits (x : ℕ) : Bool :=
  ([1,2,3,4,5,6,7,8,9,10,11,12,13,14,15] : List ℕ).any fun k =>
    @decide (HasRepeatedDigit (x ^ k)) (Classical.propDecidable _)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private theorem table :
    residues.all (fun r => (List.range 100).all fun s => hits (r + 100000000 * s)) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a217157_R1_H1_R2_H3_R1.H1 := by
  intro n hn hn'
  change n % 100000000 ∈ residues at hn'
  let s := n / 100000000 % 100
  have hs : s ∈ List.range 100 := List.mem_range.mpr (Nat.mod_lt _ (by decide))
  have okay := List.all_eq_true.mp (List.all_eq_true.mp table _ hn') _ hs
  have he : n % 10000000000 = n % 100000000 + 100000000 * s := by
    dsimp [s]
    omega
  rw [← he] at okay
  let x := n % 10000000000
  change hits x = true at okay
  unfold hits at okay
  obtain ⟨k, hk, hw⟩ := List.any_eq_true.mp okay
  have hk' : 1 ≤ k ∧ k ≤ 15 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    omega
  have hrep : HasRepeatedDigit (x ^ k) := of_decide_eq_true hw
  have hxn : x ≤ n := Nat.mod_le _ _
  have hm : n % 10 ^ 10 = x % 10 ^ 10 := by
    change n % 10000000000 = n % 10000000000 % 10000000000
    rw [Nat.mod_mod]
  have hp : n ^ k % 10 ^ 10 = x ^ k % 10 ^ 10 := Nat.ModEq.pow k hm
  refine ⟨k, hk'.1, hk'.2, ?_⟩
  obtain ⟨p, q, hpq, hlt, hdigit⟩ := hrep
  have hpq' : p < q := hpq
  have hq_lt : q < 10 := by
    have h₁ : x < 10 ^ 10 := by omega
    have h₂ : x ^ k < 10 ^ (10 * k) := by
      calc
        x ^ k < (10 ^ 10) ^ k := Nat.pow_lt_pow_of_lt_left h₁ (by omega) (by omega)
        _ = 10 ^ (10 * k) := by ring
    have h₃ : (Nat.digits 10 (x ^ k)).length ≤ 10 * k := by
      apply Nat.digits_length_le_of_lt
      <;> norm_num at h₂ ⊢ <;>
        (try omega) <;>
        (try
          {
            cases k with
            | zero => contradiction
            | succ k' =>
              simp [pow_succ, Nat.mul_add, Nat.add_mul] at h₂ ⊢
              <;> norm_num at h₂ ⊢ <;>
                (try omega) <;>
                (try
                  {
                    nlinarith [pow_pos (by norm_num : (0 : ℕ) < 10) k']
                  })
          })
    have h₄ : q < (Nat.digits 10 (x ^ k)).length := hlt
    omega
  refine ⟨p, q, hpq', ?_, ?_⟩
  · have h₁ : q < (Nat.digits 10 (n ^ k)).length := by
      rw [Nat.lt_digits_length_iff (by decide)]
      have h₂ : x ^ k ≤ n ^ k := Nat.pow_le_pow_left hxn k
      have h₃ : 10 ^ q ≤ x ^ k := by
        have h₄ : q < (Nat.digits 10 (x ^ k)).length := hlt
        rw [Nat.lt_digits_length_iff (by decide)] at h₄
        exact h₄
      exact h₃.trans h₂
    exact h₁
  · have h₁ : Nat.digit 10 (n ^ k) p = Nat.digit 10 (x ^ k) p := by
      rw [digit_eq _ _ (by omega), digit_eq _ _ (by omega),
          low_digit _ _ 10 p hp (by omega),
          low_digit _ _ 10 p hp (by omega)]
    have h₂ : Nat.digit 10 (n ^ k) q = Nat.digit 10 (x ^ k) q := by
      rw [digit_eq _ _ (by omega), digit_eq _ _ (by omega),
          low_digit _ _ 10 q hp (by omega),
          low_digit _ _ 10 q hp (by omega)]
    rw [h₁, h₂]
    exact hdigit
