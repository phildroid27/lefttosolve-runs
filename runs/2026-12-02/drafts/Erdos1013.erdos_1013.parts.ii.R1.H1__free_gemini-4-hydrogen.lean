import OMAReductions.R_Erdos1013_erdos_1013_parts_ii_R1

-- Step Erdos1013.erdos_1013.parts.ii.R1.H1: hypothesis H1 of reduction Erdos1013.erdos_1013.parts.ii.R1
-- Credit: @phildroid27
-- H1 := ∃ c : ℝ, 0 < c ∧     Tendsto (fun k : ℕ => (Erdos1013.h3 k : ℝ) / (c * (k : ℝ) ^ 2 * Real.log k)) atTop (nhds 1)
--
-- This is an OPEN problem. H1 asserts h3(k) ~ c · k² · log k for some c > 0,
-- which is the open core of Erdős Problem 1013. No such constant c is known,
-- and proving convergence of h3(k)/(k²·log k) to a positive limit would resolve
-- a long-standing open question. The accepted sibling proofs H2 and H3 establish
-- h3(k+1)/h3(k) → 1 and h3(k) ≥ k, but neither implies H1.
--
-- A complete proof cannot be written with current mathematics.

theorem OMA.solution : OMA.R_Erdos1013_erdos_1013_parts_ii_R1.H1 := by
  sorry
