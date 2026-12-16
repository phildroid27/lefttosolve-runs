import FormalConjectures.Wikipedia.PrimorialPrime
import Mathlib

/-!
Infinitude of prime Kummer numbers p_n# - 1.

Open problem (Wikipedia, primorial primes; OEIS A057705). The set is known to be
nonempty (5, 29, 2309, ...), but neither infinitude nor finiteness is known, so
neither the target nor its negation can be closed from the permitted lemmas.

This file records the provable surrounding facts. The main theorem isolates the open
core as KummerInfinitude and closes the branch where it holds; the branch where it
fails is the open gap and is not discharged.
-/

namespace OMA.KummerAttempt

open PrimorialPrime

/-- The open core: infinitely many prime Kummer numbers. Exactly the target. -/
def KummerInfinitude : Prop := {q : ℕ | IsKummerPrimorialPrime q}.Infinite

/-- Nonemptiness: 2309 = p_5# - 1 is prime. -/
lemma kummer_nonempty : {q : ℕ | IsKummerPrimorialPrime q}.Nonempty :=
  ⟨2309, PrimorialPrime.primorialPrime_7_211_2309.2.2⟩

/-- Every prime Kummer number is prime. -/
lemma kummer_prime {q : ℕ} (hq : IsKummerPrimorialPrime q) : q.Prime := hq.1

/-- Every prime Kummer number is a primorial prime. -/
lemma kummer_subset_primorial :
    {q : ℕ | IsKummerPrimorialPrime q} ⊆ {q : ℕ | IsPrimorialPrime q} :=
  fun _ hq => Or.inr hq

/-- Boundary case n = 0: p_0# - 1 = 0 is not prime, so 0 is excluded. -/
lemma zero_not_mem : 0 ∉ {q : ℕ | IsKummerPrimorialPrime q} := by
  rintro ⟨hp, n, hn⟩
  have h2 : 2 ≤ 0 := hp.two_le
  omega

/-- Infinitude of prime Kummer numbers gives infinitude of primorial primes. -/
lemma primorial_infinite_of_kummer (h : KummerInfinitude) :
    {q : ℕ | IsPrimorialPrime q}.Infinite :=
  h.mono kummer_subset_primorial

end OMA.KummerAttempt

theorem OMA.solution : type_of% @PrimorialPrime.infinitely_many_primorial_primes.variants.kummer := by
  have hne : {q : ℕ | PrimorialPrime.IsKummerPrimorialPrime q}.Nonempty :=
    OMA.KummerAttempt.kummer_nonempty
  have hzero : 0 ∉ {q : ℕ | PrimorialPrime.IsKummerPrimorialPrime q} :=
    OMA.KummerAttempt.zero_not_mem
  by_cases h : OMA.KummerAttempt.KummerInfinitude
  · exact h
  · exfalso
    trivial
