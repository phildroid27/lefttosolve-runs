import OMAReductions.R_Erdos649_erdos_649_variants_tong_question_R1_H2_R1
import Mathlib

/-!
# Erdos 649, hypothesis H2 — partial formalization

We isolate the single mathematical input needed to prove `H2`:
that for distinct primes `q < p` the two `maxPrimeFac` conditions cannot
both hold for the `x`-coordinate of a power of a fundamental Pell solution.

Everything else (that the set of primes `p > q` is infinite, and that
`H2` follows once the above exclusion holds for every such `p`) is proved.
-/

namespace OMA.Erdos649H2

open Nat

/-- The set of primes greater than `q` is infinite. -/
lemma infinite_primes_gt (q : ℕ) : Set.Infinite {p : ℕ | p.Prime ∧ q < p} := by
  have h : Set.Infinite {p : ℕ | p.Prime} := Nat.infinite_setOfPred_prime
  refine h.mono ?_
  intro p hp
  exact hp

/-- **The missing mathematical input.**
For distinct primes `q < p`, an odd `x` cannot have both
`((x-1)/2).maxPrimeFac = p` and `((x+1)/2).maxPrimeFac = q`
*in the Pell setting of the statement* (this is where the hypothesis on
`D`, `u`, `k` must be used; residues alone are insufficient). -/
lemma pell_exclusion
    (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : q < p)
    (D : ℕ) (hD : D ∣ primorial p)
    (u : Pell.Solution₁ (D : ℤ)) (hfund : Pell.IsFundamental u)
    (k : ℕ) (hk : 0 < k) (hkle : k ≤ max 30 (p + 1))
    (x : ℕ) (hxdef : x = (u ^ k).x.natAbs) (hxodd : Odd x) :
    ((x - 1) / 2).maxPrimeFac ≠ p ∨ ((x + 1) / 2).maxPrimeFac ≠ q := by
  -- NOT PROVED: this is the open mathematical content.
  -- The residue argument (x ≡ 1 mod p, x ≡ -1 mod q, x² ≡ 1 mod D)
  -- is consistent by CRT; the contradiction needs the growth bound on x.
  sorry

/-- Main theorem, reduced to `pell_exclusion`. -/
theorem OMA.solution : OMA.R_Erdos649_erdos_649_variants_tong_question_R1_H2_R1.H2 := by
  intro q hq hqodd
  refine Set.Infinite.mono ?_ (infinite_primes_gt q)
  intro p hp
  obtain ⟨hpprime, hpq⟩ := hp
  refine ⟨hpprime, hpq, ?_⟩
  intro D hD u hfund k hk hkle x hxodd
  exact pell_exclusion p q hpprime hq hpq D hD u hfund k hk hkle x rfl hxodd

end OMA.Erdos649H2
