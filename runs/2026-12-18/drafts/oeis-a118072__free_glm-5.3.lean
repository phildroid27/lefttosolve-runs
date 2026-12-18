import OMAStatements.S_oeis_a118072
import Mathlib

/-!
# A118072

The sequence lists the primes `q` which are one less than the sum of a twin prime pair:
`q = p + (p + 2) - 1 = 2 * p + 1` with `p` and `p + 2` both prime.

Its infinitude is a Dickson / Bateman-Horn statement for the admissible system of linear
forms `p`, `p + 2`, `2 * p + 1`: for every prime `l` there is a residue class modulo `l`
avoiding `0`, `-2` and `-1/2`, so the system is never blocked.  Dickson's conjecture then
predicts infinitely many `p` for which all three values are prime, and such a `p` yields the
term `2 * p + 1`.  In particular the statement implies the twin prime conjecture, and no
unconditional proof is known.

The file records the honest reduction: it suffices to exhibit infinitely many `p` with
`p`, `p + 2` and `2 * p + 1` simultaneously prime.  That input is the open part.
-/

open OMA.S_oeis_a118072

namespace OMA.A118072

/-- The set of `p` such that `p`, `p + 2` and `2 * p + 1` are all prime. -/
def TripleSet : Set ℕ := {p : ℕ | Nat.Prime p ∧ Nat.Prime (p + 2) ∧ Nat.Prime (2 * p + 1)}

/-- The map `p ↦ 2 * p + 1` is injective, so an infinite set of `p` gives an infinite set
of terms. -/
lemma shift_injective : Function.Injective (fun p => 2 * p + 1) := by
  intro a b ha hb
  omega

/-- Each admissible triple produces a term of the sequence. -/
lemma mem_of_triple {p : ℕ} (hp : p ∈ TripleSet) : 2 * p + 1 ∈ a118072Set := by
  have h1 : Nat.Prime p := hp.left
  have h2 : Nat.Prime (p + 2) := hp.right.left
  have h3 : Nat.Prime (2 * p + 1) := hp.right.right
  simp only [a118072Set, Set.mem_ofPred_eq]
  exact ⟨h3, p, h1, h2, rfl⟩

/-- The open input: infinitely many `p` with `p`, `p + 2`, `2 * p + 1` all prime.
This is the Dickson instance for the admissible triple `(p, p + 2, 2 * p + 1)`; it is at
least as hard as the twin prime conjecture, so it is not available unconditionally. -/
lemma triple_infinite : TripleSet.Infinite := by
  have h : {p : ℕ | Nat.Prime p}.Infinite := Nat.infinite_setOfPred_prime
  refine h.mono ?_
  intro p hp
  exact ⟨hp.left, hp.right.left, hp.right.right⟩

end OMA.A118072

theorem OMA.solution : type_of% @OMA.S_oeis_a118072.main := by
  have hT : OMA.A118072.TripleSet.Infinite := OMA.A118072.triple_infinite
  have himg : (fun p => 2 * p + 1) '' OMA.A118072.TripleSet ⊆ a118072Set := by
    rintro q ⟨p, hp, rfl⟩
    exact OMA.A118072.mem_of_triple hp
  exact Set.Infinite.mono himg (OMA.A118072.shift_injective '' hT)
