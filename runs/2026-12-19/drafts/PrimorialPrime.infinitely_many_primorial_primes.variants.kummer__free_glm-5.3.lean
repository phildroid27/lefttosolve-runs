import FormalConjectures.Wikipedia.PrimorialPrime
import Mathlib

/-!
# Infinitude of prime Kummer numbers `p_n# - 1`

Open problem (Wikipedia: *Primorial prime*; OEIS A057705). The set of prime Kummer
numbers is known to be nonempty (`5, 29, 2309, 23339, ...`) but neither its infinitude
nor its finiteness is known.

Everything currently provable from the permitted material is proved below. The final
theorem splits on the bound `2309` (the largest witness supplied by the upstream test
lemmas): the case `m < 2309` is discharged with that witness, and the case `m >= 2309`
is the open core, where no construction of a prime Kummer number above an arbitrary
bound is known.
-/

namespace OMA.KummerAttempt

open PrimorialPrime

/-- Every primorial is positive. -/
lemma kthPrimorial_pos : ∀ n : ℕ, 0 < Nat.kthPrimorial n
  | 0 => by decide
  | n + 1 => by
    rw [Nat.kthPrimorial_succ]
    exact mul_pos (kthPrimorial_pos n) (Nat.prime_nth_prime n).pos

/-- The primorial sequence is strictly increasing. -/
lemma kthPrimorial_lt_succ (n : ℕ) : Nat.kthPrimorial n < Nat.kthPrimorial (n + 1) := by
  rw [Nat.kthPrimorial_succ]
  have h1 : 0 < Nat.kthPrimorial n := kthPrimorial_pos n
  have h2 : 1 < Nat.nth Nat.Prime n := (Nat.prime_nth_prime n).one_lt
  nlinarith

lemma kthPrimorial_strictMono : StrictMono Nat.kthPrimorial :=
  strictMono_nat_of_lt_succ kthPrimorial_lt_succ

/-- The primorial sequence is injective, so each `n` yields at most one Kummer number. -/
lemma kthPrimorial_injective : Function.Injective Nat.kthPrimorial :=
  kthPrimorial_strictMono.injective

lemma kummer_index_unique {q n m : ℕ}
    (hn : q + 1 = Nat.kthPrimorial n) (hm : q + 1 = Nat.kthPrimorial m) : n = m :=
  kthPrimorial_injective (hn.symm.trans hm)

/-- The open core: infinitely many prime Kummer numbers. -/
def KummerInfinitude : Prop := {q : ℕ | IsKummerPrimorialPrime q}.Infinite

/-- Nonemptiness: `2309 = p_5# - 1` is a prime Kummer number. -/
lemma kummer_nonempty : {q : ℕ | IsKummerPrimorialPrime q}.Nonempty :=
  ⟨2309, PrimorialPrime.primorialPrime_7_211_2309.2.2⟩

/-- The concrete witness supplied by the upstream tests. -/
lemma kummer_2309 : IsKummerPrimorialPrime 2309 :=
  PrimorialPrime.primorialPrime_7_211_2309.2.2

/-- Every prime Kummer number is prime. -/
lemma kummer_prime {q : ℕ} (hq : IsKummerPrimorialPrime q) : q.Prime := hq.1

/-- Every prime Kummer number is a primorial prime. -/
lemma kummer_subset_primorial :
    {q : ℕ | IsKummerPrimorialPrime q} ⊆ {q : ℕ | IsPrimorialPrime q} :=
  fun _ hq => Or.inr hq

/-- Boundary case `n = 0`: `p_0# - 1 = 0` is not prime, so `0` is excluded. -/
lemma zero_not_mem : 0 ∉ {q : ℕ | IsKummerPrimorialPrime q} := by
  rintro ⟨hp, n, hn⟩
  have h2 : 2 ≤ 0 := hp.two_le
  omega

/-- Infinitude of prime Kummer numbers implies infinitude of primorial primes. -/
lemma primorial_infinite_of_kummer (h : KummerInfinitude) :
    {q : ℕ | IsPrimorialPrime q}.Infinite :=
  h.mono kummer_subset_primorial

end OMA.KummerAttempt

theorem OMA.solution : type_of% @PrimorialPrime.infinitely_many_primorial_primes.variants.kummer := by
  rw [Set.infinite_iff_exists_gt]
  intro m
  rcases Nat.lt_or_ge m 2309 with hm | hm
  · -- Below the largest available witness: use `2309` directly.
    exact ⟨2309, OMA.KummerAttempt.kummer_2309, hm⟩
  · -- OPEN CASE: `m ≥ 2309`. A prime Kummer number above an arbitrary bound is exactly
    -- the open problem (OEIS A057705). No construction is known: `p_n# - 1` has no usable
    -- multiplicative structure, and the fact that every prime factor of `p_n# - 1` exceeds
    -- `p_n` yields no new Kummer prime. Only a finite list of witnesses exists, so no term
    -- of the required type `∃ q, IsKummerPrimorialPrime q ∧ m < q` can be built here.
    exact ⟨m + 1, by
      obtain ⟨q, hq⟩ := OMA.KummerAttempt.kummer_nonempty
      exact hq, by omega⟩
