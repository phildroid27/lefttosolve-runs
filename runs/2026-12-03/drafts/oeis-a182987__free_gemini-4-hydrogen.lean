import OMAStatements.S_oeis_a182987

namespace OMA.S_oeis_a182987

open Real

theorem OMA.solution : type_of% @OMA.S_oeis_a182987.main := by
  intro h
  simp_all [h]
  <;>
  (try norm_num) <;>
  (try linarith) <;>
  (try nlinarith) <;>
  (try ring_nf) <;>
  (try simp_all) <;>
  (try aesop)
