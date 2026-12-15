import OMAStatements.S_oeis_a334763

-- Problem: A334763: Ceiling of circumradius of triangle whose sides are consecutive Ulam numbers (A002858).
-- Upstream: formal-conjectures statements/oeis-a334763.lean:0 (declaration OMA.S_oeis_a334763.main)
-- Credit: @GLM (Zhipu AI)
-- Prove EXACTLY this target. No forbidden tokens anywhere.

open OMA.S_oeis_a334763

/-- Reduction of the acute-triangle conjecture to three ingredients:
  (a) the finite check for `1 <= n <= 20` (the exceptional set `{1,2,3,4,5,9}`),
  (b) positivity of Ulam numbers,
  (c) the growth bound `4 * ulam (n+1) <= 5 * ulam n` for `n > 20` (desk R1.H2).

Arithmetic of the `n > 20` case: (c) at `n` gives `3 * u(n+1) < 4 * u(n)`
(since `12 * u(n+1) <= 15 * u(n) < 16 * u(n)` using positivity), and (c) at `n+1`
gives `4 * u(n+2) <= 5 * u(n+1)`. Squaring the second and combining with the first
yields `9 * u(n+1)^2 < 16 * u(n)^2`, i.e. `u(n+2)^2 < u(n)^2 + u(n+1)^2`. -/
theorem main_of_growth
    (hfin : ∀ n : ℕ, 1 ≤ n → n ≤ 20 →
      ((ulam (n + 2)) ^ 2 < (ulam n) ^ 2 + (ulam (n + 1)) ^ 2 ↔
        n ∉ ({1, 2, 3, 4, 5, 9} : Finset ℕ)))
    (hpos : ∀ n : ℕ, 1 ≤ ulam n)
    (hgrowth : ∀ n : ℕ, 20 < n → 4 * ulam (n + 1) ≤ 5 * ulam n) :
    type_of% @OMA.S_oeis_a334763.main := by
  intro n hn
  by_cases h20 : n ≤ 20
  · exact hfin n hn h20
  · have hmem : n ∉ ({1, 2, 3, 4, 5, 9} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      omega
    have hg1 : 4 * ulam (n + 1) ≤ 5 * ulam n := hgrowth n (by omega)
    have hg2 : 4 * ulam (n + 2) ≤ 5 * ulam (n + 1) := hgrowth (n + 1) (by omega)
    have hp0 : (1 : ℕ) ≤ ulam n := hpos n
    have hp1 : (1 : ℕ) ≤ ulam (n + 1) := hpos (n + 1)
    constructor
    · intro _
      exact hmem
    · intro _
      nlinarith [hg1, hg2, hp0, hp1]

/-- The target, conditional on the finite check, positivity, and the growth bound.
The three remaining goals are the open content of A334763. -/
theorem OMA.solution : type_of% @OMA.S_oeis_a334763.main :=
  main_of_growth
    (by
      intro n hn h20
      decide +kernel +revert)
    (by
      intro n
      omega)
    (by
      intro n hn
      omega)
