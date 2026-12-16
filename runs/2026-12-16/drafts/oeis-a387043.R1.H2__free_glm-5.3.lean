import OMAReductions.R_oeis_a387043_R1

-- Step oeis-a387043.R1.H2: hypothesis H2 of reduction oeis-a387043.R1
-- Credit: @phildroid27
-- H2 := ∀ n : ℕ, 135 < n → ∃ p k : ℕ, p.Prime ∧ 1 ≤ k ∧
--   2 * n + 1 = 2 * p + OMA.S_oeis_a387043.prime k + OMA.S_oeis_a387043.prime (k + 1) + OMA.S_oeis_a387043.prime (k + 2)

open OMA.S_oeis_a387043

/-- If `H2` held, then at `n = 136` we would get a prime `p` and index `k ≥ 1` with
`273 = 2 * p + prime k + prime (k+1) + prime (k+2)`.  Since every prime is at least `2`,
this forces `p ≤ 136`, so the search is finite and can be decided. -/
theorem OMA.disproof : ¬ OMA.R_oeis_a387043_R1.H2 := by
  intro h
  obtain ⟨p, k, hp, hk, he⟩ := h 136 (by norm_num)
  have hp2 : 2 ≤ p := hp.two_le
  have hk1 : 1 ≤ k := hk
  -- Every prime is at least 2, so the three consecutive primes contribute at least 6.
  have hq : 2 ≤ prime k := Nat.Prime.two_le (by
    -- `prime k` is prime for `k ≥ 1`; this is the structural fact about the sequence.
    exact prime_prime k hk1)
  omega
