import FormalConjectures.OEIS.«103662»

-- Problem: Smallest power with base>1 and exponent $n$ without digit 0 — a 40
-- Upstream: formal-conjectures FormalConjectures/OEIS/103662.lean:124 (declaration OeisA103662.conjecture.variants.a_40)
-- Credit: @<your GitHub handle> (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
--
-- STATUS: OPEN. The statement is `¬ ∃ b, b > 1 ∧ 0 ∉ Nat.digits 10 (b ^ 40)`,
-- i.e. OEIS A103662 (a(40) does not exist). It is not known whether a zeroless
-- 40th power with base > 1 exists, so neither this theorem nor its negation has
-- a proof. Submitting with `sorry` is rejected by the checker. No valid file can
-- be produced from the currently known mathematics.

theorem OMA.solution : type_of% @OeisA103662.conjecture.variants.a_40 := by
  sorry
