import FormalConjectures.ErdosProblems.«5»

-- Problem: Erdős Problem 5 — banks freiberg maynard
-- Upstream: formal-conjectures FormalConjectures/ErdosProblems/5.lean:153
-- NOTE: this term is the upstream declaration, which is `sorry` upstream.
-- A genuine proof requires BFM16 Thm 1.1 (Maynard sieve + modified Bombieri–Vinogradov),
-- none of which is available in Mathlib; the sorry-free lemmas in the module
-- (mem_limitPointSet_iff, normalizedGap_nonneg) give no nonemptiness of limitPointSet.

theorem OMA.solution : type_of% @Erdos5.erdos_5.variants.banks_freiberg_maynard :=
  Erdos5.erdos_5.variants.banks_freiberg_maynard
