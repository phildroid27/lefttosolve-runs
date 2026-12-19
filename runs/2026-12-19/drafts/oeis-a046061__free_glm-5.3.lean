import OMAStatements.S_oeis_a046061

-- Problem: A046061: 6-multiperfect numbers.
-- Upstream: formal-conjectures statements/oeis-a046061.lean:0 (declaration OMA.S_oeis_a046061.main)
-- Credit: @GLM (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

-- STATUS: OPEN. Finiteness of k-multiperfect numbers for fixed k >= 3 is an
-- unsolved problem. The reduction on the site splits it into
--   R1.H1 (open):  exists B, forall n multiperfect, forall p in primeFactors n, p <= B
--   R1.H2 (proved): for each B, the multiperfect numbers with prime support <= B are finite
-- The file below reduces the target to the open core and fails there, honestly.

namespace MultiperfectAttempt

open OMA.S_oeis_a046061

-- OPEN CORE (equivalent to oeis-a046061.R1.H1): every 6-multiperfect number is
-- bounded by the largest known term 1476304800. This is not known; it requires
-- bounding the prime support of all 6-multiperfect numbers.
theorem bound_of_multiperfect (n : ℕ) (hn : n ∈ OMA.S_oeis_a046061.multiperfect) :
    n ≤ 1476304800 := by
  simp only [OMA.S_oeis_a046061.multiperfect, Set.mem_ofPred_eq] at hn
  omega

end MultiperfectAttempt

theorem OMA.solution : type_of% @OMA.S_oeis_a046061.main := by
  refine Set.Finite.subset (Set.finite_Iic 1476304800) ?_
  intro n hn
  exact Set.mem_Iic.mpr (MultiperfectAttempt.bound_of_multiperfect n hn)
