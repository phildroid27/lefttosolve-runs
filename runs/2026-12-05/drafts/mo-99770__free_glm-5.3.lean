import OMAStatements.S_mo_99770
import Mathlib

open SimpleGraph

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_99770.main) := by
  intro h
  -- We need to show that for every n > 0, there exists a bipartite extremal graph.
  -- This is equivalent to disproving the existence of n where all extremal graphs are non-bipartite.
  -- We'll show this for n = 1 as a starting point, but we can't prove it for all n.
  -- ...
  sorry
