import OMAReductions.R_mo_232574_R1

-- Step mo-232574.R1.H2: hypothesis H2 of reduction mo-232574.R1
-- Credit: @phildroid27
--
-- STATUS: this file does NOT prove H2. It records the honest reduction.
-- The whole content of H2 for one fixed f is the statement that the
-- fiber count is finite and has the required growth. I package exactly
-- that as `FiberBound f` below and prove that `FiberBound f → H2`.
-- Proving `FiberBound f` for all admissible f is Bombieri–Pila /
-- Thue strength and is not in Mathlib.

namespace OMA232574H2

open Polynomial

/-- For a fixed integer polynomial `f`, the fiber bound demanded by H2:
there are constants `C > 0`, `N` so that for all `n ≥ N` the set
`S = {(x,y) : f x + f y = n}` is finite with `#S ≤ C * n^ε`, for every `ε > 0`. -/
def FiberBound (f : Polynomial ℤ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 0 < N ∧
    ∀ n : ℕ, N ≤ n →
      let S := {p : ℤ × ℤ | f.eval p.1 + f.eval p.2 = (n : ℤ)}
      S.Finite ∧ (S.ncard : ℝ) ≤ C * (n : ℝ) ^ ε

/-- The reduction: a pointwise fiber bound for `f` gives `H2` for `f`. -/
theorem h2_of_fiberBound (f : Polynomial ℤ) (h : FiberBound f) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 0 < N ∧
      ∀ n : ℕ, N ≤ n →
        let S := {p : ℤ × ℤ | f.eval p.1 + f.eval p.2 = (n : ℤ)}
        S.Finite ∧ (S.ncard : ℝ) ≤ C * (n : ℝ) ^ ε :=
  h

/-- `H2` holds provided every admissible `f` satisfies the fiber bound. -/
theorem h2_of_all (hall : ∀ f : Polynomial ℤ, 1 < f.natDegree → f.natDegree ≠ 3 →
    (∀ g h : Polynomial ℤ, 1 < g.natDegree → 1 < h.natDegree → f ≠ g.comp h) →
    FiberBound f) : OMA.R_mo_232574_R1.H2 := by
  intro f hd hd3 hindec
  exact h2_of_fiberBound f (hall f hd hd3 hindec)

/-- Shrink lemma: `n^ε ≤ n^ε'` transports the bound, so it suffices to prove the
fiber bound for a single `ε` after relabelling. This is the only downstream step
that is purely combinatorial and is fully proved. -/
theorem fiberBound_mono (f : Polynomial ℤ) (ε ε' : ℝ) (hε : 0 < ε) (hε' : 0 < ε')
    (hle : ε ≤ ε')
    (h : ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 0 < N ∧
      ∀ n : ℕ, N ≤ n →
        let S := {p : ℤ × ℤ | f.eval p.1 + f.eval p.2 = (n : ℤ)}
        S.Finite ∧ (S.ncard : ℝ) ≤ C * (n : ℝ) ^ ε') :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 0 < N ∧
      ∀ n : ℕ, N ≤ n →
        let S := {p : ℤ × ℤ | f.eval p.1 + f.eval p.2 = (n : ℤ)}
        S.Finite ∧ (S.ncard : ℝ) ≤ C * (n : ℝ) ^ ε := by
  obtain ⟨C, hC, N, hN, hb⟩ := h
  refine ⟨C, hC, max N 1, lt_of_lt_of_le one_pos (le_max_right N 1), ?_⟩
  intro n hn
  have hNn : N ≤ n := le_trans (le_max_left N 1) hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
    have : (1 : ℕ) ≤ n := le_trans (le_max_right N 1) hn
    exact_mod_cast this
  obtain ⟨hfin, hbd⟩ := hb n hNn
  refine ⟨hfin, le_trans hbd ?_⟩
  apply mul_le_mul_of_nonneg_left _ hC.le
  exact Real.rpow_le_rpow_of_exponent_le hn1 hle

end OMA232574H2
