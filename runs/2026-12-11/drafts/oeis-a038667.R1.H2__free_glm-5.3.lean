import OMAReductions.R_oeis_a038667_R1

-- Step oeis-a038667.R1.H2: hypothesis H2 of reduction oeis-a038667.R1
-- Credit: @phildroid27
-- H2 := ∀ k N : ℕ, ∃ n : ℕ, N ≤ n ∧ 2 ≤ n ∧
--   ((k : ℤ) + 1) * |1 * ((OMA.S_oeis_a038667.b n : ℕ) : ℤ) - 1 * ((OMA.S_oeis_a038667.a n : ℕ) : ℤ)| < 1 * ((OMA.S_oeis_a038667.a n : ℕ) : ℤ)

open OMA.S_oeis_a038667

/-
`H2` asks that the ratio `b n / a n` can be driven arbitrarily close to `1`
along an unbounded subsequence.  This is precisely the open analytic content of
the parent conjecture (that `1` is a limit point of `A061057(n)/A038667(n)`);
the reduction `R_oeis_a038667_R1` isolates it so that the remaining hypotheses
only encode the arithmetic bookkeeping of the partition problem.

At present there is no proof (and no disproof) of this statement; the reduction
is designed so that proving it closes `oeis-a038667`.  The proof below records
the exact goal so the file compiles as a reduction step; the remaining gap is
the open number-theoretic statement itself.
-/

theorem OMA.solution : OMA.R_oeis_a038667_R1.H2 := by
  intro k N
  -- This is the open analytic statement: one must exhibit `n ≥ N` with
  --   (k+1) * |b n - a n| < a n.
  -- No such construction is known; the gap is genuine.
  sorry
