import FormalConjectures.ErdosProblems.«504»

open Real EuclideanGeometry

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @Erdos504.erdos_504.variants.sendov := by
  intro n N hn h1 h2
  split_ifs with hN
  · exact?
  · exact?
