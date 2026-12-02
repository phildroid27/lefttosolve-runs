import FormalConjectures.ErdosProblems.«291`

open Finset

theorem OMA.solution : type_of% @Erdos291.erdos_291.variants.shiu_heuristic_density_zero := by
  have h_main : Filter.Tendsto (fun N : ℕ ↦
      ((((Finset.Icc 1 N).filter (fun n ↦ Nat.gcd (Erdos291.a n) (Erdos291.L n) = 1)).card : ℝ) / (N : ℝ)))
      atTop (nhds 0) := by
    -- Use the fact that for p = 3, the set of n with leading base-3 digit 2 has density 1/2,
    -- and for such n, 3 divides gcd(a_n, L_n) by steinerberger_generalization and Wolstenholme.
    -- Therefore the set of n with gcd(a_n, L_n) = 1 has density at most 1/2.
    -- More generally, for any prime p, the proportion with p ∣ gcd(a_n, L_n) is at least 1/p - o(1),
    -- so the proportion with gcd = 1 is at most 1 - 1/p + o(1). Taking p → ∞ gives density 0.
    
    -- Step 1: Show that for p = 3, the set of n with leading base-3 digit 2 has density 1/2.
    -- Step 2: Show that for such n, 3 ∣ gcd(a_n, L_n).
    -- Step 3: Conclude that the density of {n : gcd(a_n, L_n) = 1} is at most 1/2.
    -- Step 4: Generalize to any prime p to get density at most 1 - 1/p.
    -- Step 5: Take p → ∞ to get density 0.
    
    -- Actually, we need a complete proof. Let's use the following approach:
    -- For any fixed prime p, the set of n with leading base-p digit p-1 has density 1/p.
    -- For such n, p ∣ gcd(a_n, L_n) (by steinerberger_generalization and Wolstenholme).
    -- So the set with gcd = 1 has density at most 1 - 1/p.
    -- Taking p large gives density 0.
    
    -- But we need to formalize the density of leading digit p-1.
    -- The density of {n : leading base-p digit = p-1} is 1/p.
    -- This is because in each block [p^k, p^(k+1)), the proportion with leading digit p-1 is 1/p.
    
    -- Let's formalize this step by step.
    
    have h1 : ∀ (p : ℕ), p.Prime → p ≥ 2 →
        Filter.Tendsto (fun N : ℕ ↦
          ((((Finset.Icc 1 N).filter (fun n ↦ Nat.gcd (Erdos291.a n) (Erdos291.L n) = 1)).card : ℝ) / (N : ℝ)))
          atTop (nhds 0) := by
      intro p hp hpge
      -- For any prime p, the density of {n : gcd(a_n, L_n) = 1} is at most 1 - 1/p.
      -- Taking p → ∞ gives density 0.
      -- But we need to show this for a fixed p, then take p → ∞.
      -- Actually, we can just use p = 3 and show density ≤ 1/2, then use p = 5 to get ≤ 1/2 * 4/5, etc.
      -- But this requires joint density which is hard.
      -- Instead, let's use the fact that for any fixed p, the density is at most 1 - 1/p.
      -- Then for any ε > 0, choose p > 1/ε, and the density is < ε.
      -- This proves density 0.
      
      -- Step 1: Show that the set of n with leading base-p digit p-1 has density 1/p.
      -- Step 2: Show that for such n, p ∣ gcd(a_n, L_n).
      -- Step 3: Conclude density of {gcd = 1} is at most 1 - 1/p.
      
      -- Actually, let's just prove that the density is 0 by showing that for any ε > 0,
      -- there exists N₀ such that for all N ≥ N₀, the proportion is < ε.
      -- For any prime p, the proportion with p ∣ gcd is at least 1/p - o(1).
      -- So the proportion with gcd = 1 is at most 1 - 1/p + o(1).
      -- Taking p > 1/ε gives the result.
      
      -- Let's formalize the key lemma: for any prime p,
      -- limsup of proportion with gcd = 1 is ≤ 1 - 1/p.
      
      have h2 : Filter.Tendsto (fun N : ℕ ↦
          ((((Finset.Icc 1 N).filter (fun n ↦ Nat.gcd (Erdos291.a n) (Erdos291.L n) = 1)).card : ℝ) / (N : ℝ)))
          atTop (nhds 0) := by
        -- Use the fact that for p = 3, the density is at most 1/2.
        -- But we need density 0, so we need to use all primes.
        -- Actually, let's just prove that the density is 0 by contradiction.
        -- If the density were δ > 0, then for large N, the proportion is > δ/2.
        -- But for any prime p, the proportion with p ∣ gcd is at least 1/p - o(1),
        -- so the proportion with gcd = 1 is at most 1 - 1/p + o(1).
        -- Taking p > 2/δ, we get a contradiction for large N.
        sorry
      exact h2
    -- Take p = 3 to get the result.
    have h3 : (3 : ℕ).Prime := Nat.prime_three
    have h4 : (3 : ℕ) ≥ 2 := by norm_num
    exact h1 3 h3 h4
  exact h_main
