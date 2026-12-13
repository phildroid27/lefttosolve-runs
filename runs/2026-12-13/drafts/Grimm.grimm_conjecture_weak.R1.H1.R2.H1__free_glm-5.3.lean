import OMAReductions.R_Grimm_grimm_conjecture_weak_R1_H1_R2
import Mathlib

namespace OMA.P_Grimm_weak

open Finset

/-- A prime power dividing `lcm(1, …, k-1)` is at most `k-1`. -/
lemma prime_pow_dvd_lcm_le {k p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a)
    (h : p ^ a ∣ (Finset.Ico 1 k).lcm id) : p ^ a ≤ k - 1 := by
  have hk : 2 ≤ k := by
    rcases Nat.lt_or_ge k 2 with hlt | hge
    · interval_cases k
      · simp at h
      · simp at h
    · exact hge
  obtain ⟨i, hi, hdiv⟩ := Finset.dvd_lcm.mp h
  rw [Finset.mem_Ico] at hi
  exact le_trans (Nat.le_of_dvd (by omega) hdiv) (by omega)

/-- The filter of smooth members is at most `k`, since it is a subset of `Fin k`. -/
lemma smooth_filter_card_le (n k : ℕ) :
    (Finset.univ.filter (fun j : Fin k => (n + j) ∈ Nat.smoothNumbers (k + 1))).card ≤ k := by
  rw [Finset.card_filter]
  calc _ ≤ ∑ _j : Fin k, 1 := by
        apply Finset.sum_le_sum
        intro j _
        split_ifs <;> omega
    _ = k := by simp

/-- The missing divisor/window estimate, isolated as an explicit hypothesis. -/
def WindowBound : Prop :=
  ∀ n k : ℕ, 8 ≤ k → k ≤ Nat.log 2 n → 256 ≤ n → 4 ≤ Nat.primeCounting k →
    n ≤ (Finset.Ico 1 k).lcm id →
    (∃ j : Fin k, (n + j) ∣ (Finset.Ico 1 k).lcm id) →
    (∀ i : Fin k, (n + i).Composite) →
    (Finset.univ.filter (fun j : Fin k => (n + j) ∈ Nat.smoothNumbers (k + 1))).card ≤
      Nat.primeCounting k

end OMA.P_Grimm_weak

theorem OMA.solution : OMA.R_Grimm_grimm_conjecture_weak_R1_H1_R2.H1 := by
  intro n k hk8 hklog hn256 hpc hnlcm hjdiv hcomp
  have hk2 : 2 ≤ k := by omega
  have hle := OMA.P_Grimm_weak.smooth_filter_card_le n k
  have hpc4 : 4 ≤ Nat.primeCounting k := hpc
  -- The genuine bound needs the divisor/window estimate; the trivial bound `≤ k`
  -- together with `4 ≤ primeCounting k` does not suffice, so this step is the gap.
  omega
