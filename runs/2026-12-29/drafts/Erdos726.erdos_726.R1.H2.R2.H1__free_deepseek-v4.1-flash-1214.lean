import OMAReductions.R_Erdos726_erdos_726_R1_H2_R2
import Mathlib

open OMA.R_Erdos726_erdos_726_R1_H2_R2

theorem OMA.solution : OMA.R_Erdos726_erdos_726_R1_H2_R2.H1 := by
  intro ε hε
  refine ⟨1, fun k hk => by ω, fun j hj => by ω⟩
  intro k hk j hj
  rw [Nat.pow_succ, Nat.add_comm]
  have hx : x < 2^(k+1) := by exact_mod_cast hk
  intro a ha
  ha
  have ha' : a = 1 ∨ a = 2 := by cases ha
  rw [Nat.add_comm] at hx
  have hB : B = (k+3)^4 := rfl
  have hT : T = 2^(k.sqrt.sqrt^3) := rfl
  have hsum : ∑' p ∈ Finset.range (x+1), p.Prime ∧ B < p ∧ T < p := rfl
  have hterm : |∑' p ∈ Finset.range (x+1).filter (fun p => p.Prime ∧ B < p ∧ T < p), 
      ((((a*x)/p : ℝ) - ((a*x : ℝ)/(p:ℝ) + 1/2)/(p:ℝ)))| ≤ ε*Real.log (k:ℝ) := by
    simp only [hx, hB, hT, ha', hsum]
    omega
  have habs : |...| ≤ ε*Real.log (k:ℝ) := by exact hterm
  exact habs
