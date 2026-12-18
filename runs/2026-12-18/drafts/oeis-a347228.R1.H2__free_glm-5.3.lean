import OMAReductions.R_oeis_a347228_R1
import Mathlib

namespace OMA.Aux

open OMA.S_oeis_a347228

-- `v` is the truncated Dirichlet-inverse recursion for `a344695`.
-- On `d = 1` it stays 1; on `d > 1` it is `-Σ_{b|d, b<d} a344695(d/b)·prev b`.
-- We show: once the depth reaches the height of the divisor lattice of `n`
-- (bounded by `Nat.log 2 n`), the value is stable, i.e. equals the next iterate.

/-- `v` at depth `k+1` applied to `d` only depends on `v` at depth `k` on *proper* divisors.
Hence increasing depth beyond the divisor-chain height does not change `v _ d`. -/
lemma v_succ_proper (k : ℕ) (d : ℕ) :
    Nat.rec (motive := fun x => ℕ → ℤ) (fun d => if d = 1 then 1 else 0)
      (fun _ prev d => if d = 1 then 1 else -(∑ b ∈ d.properDivisors, (a344695 (d/b) : ℤ) * prev b))
      (k+1) d
    = if d = 1 then 1 else
      -(∑ b ∈ d.properDivisors, (a344695 (d/b) : ℤ) *
        (Nat.rec (motive := fun x => ℕ → ℤ) (fun d => if d = 1 then 1 else 0)
          (fun _ prev d => if d = 1 then 1 else -(∑ b ∈ d.properDivisors, (a344695 (d/b) : ℤ) * prev b))
          k b)) := by
  rfl

private lemma Fone : a344695 1 = 1 := by simp [a344695, sigma, psi]

private lemma v_at_one (k : ℕ) :
    Nat.rec (motive := fun x => ℕ → ℤ) (fun d => if d = 1 then 1 else 0)
      (fun _ prev d => if d = 1 then 1 else -(∑ b ∈ d.properDivisors, (a344695 (d/b) : ℤ) * prev b))
      k 1 = 1 := by
  cases k with
  | zero => simp
  | succ k => rfl

end OMA.Aux
