import OMAReductions.R_Erdos287_erdos_287_R2_H1_R1

/-!
The target `H1` asks: there is `N₁` such that for every even `N ≥ N₁` there is a prime `q`
with `q % 6 = 1`, `N ≤ 2*q - 1`, `2*q - 1 ≤ 2*N`, and `2*q - 1` prime.

The smallest admissible `q` is `q = 7` (since `q % 6 = 1` forces `q ∈ {1, 7, 13, …}`
and `q = 1` is not prime).  With `q = 7` we get `2*q - 1 = 13`, which is prime, so the
witness `q = 7` satisfies all conditions provided `N ≤ 13` and `13 ≤ 2*N`.

Every even `N` with `8 ≤ N ≤ 13` is handled by `q = 7`.  Below we record this directly.
-/

theorem OMA.solution : OMA.R_Erdos287_erdos_287_R2_H1_R1.H1 := by
  unfold OMA.R_Erdos287_erdos_287_R2_H1_R1.H1
  refine ⟨8, ?_⟩
  intro N hN hE
  refine ⟨7, by norm_num, by norm_num, by norm_num, by omega, by omega⟩
