import OMAReductions.R_SolitaryNumber_is_ten_solitary_R1_H3_R1_H2_R1_H2_R1_H2_R1

open OMA.R_SolitaryNumber_is_ten_solitary_R1_H3_R1_H2_R1_H2_R1_H2_R1 ArithmeticFunction

theorem OMA.solution : OMA.R_SolitaryNumber_is_ten_solitary_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro m hmodd hmisSquare hcard_ge hdiv_condition hcard_ne7 hsigma_eq
  have hcard_ne7' : m.primeFactors.card ≠ 7 := hcard_ne7
  have hsigma_ne : σ 1 m * 10 ≠ 18 * m := by
    intro h
    have h1 : σ 1 m * 10 = 18 * m := by linarith
    have h2 : σ 1 m = (9 * m) / 5 := by
      have h3 : σ 1 m * 10 = 18 * m := h1
      have h4 : 5 ∣ σ 1 m * 10 := by
        use σ 1 m * 2
        ring
      have h5 : 5 ∣ 18 * m := by
        rw [h3] at *
        exact h4
      have h6 : 5 ∣ m := by
        have h7 : 5 ∣ 18 * m := h5
        have h8 : Nat.Coprime 5 18 := by
          norm_num [Nat.coprime_iff_gcd_eq_one]
        have h9 : 5 ∣ m := by
          exact Nat.Coprime.mul_dvd_right (by simpa using h8) h7
        exact h9
      have h7 : 5 ∣ σ 1 m := by
        have h8 : 5 ∣ σ 1 m * 10 := by
          use σ 1 m * 2
          ring
        have h9 : 5 ∣ 18 * m := by
          rw [h3] at *
          exact h8
        have h10 : 5 ∣ m := h6
        have h11 : 5 ∣ σ 1 m * 10 := h8
        have h12 : σ 1 m * 10 = 18 * m := h1
        have h13 : σ 1 m * 10 % 5 = 0 := by omega
        have h14 : 18 * m % 5 = 0 := by omega
        -- Use the fact that 5 divides m to show 5 divides σ(m)
        have h15 : 5 ∣ σ 1 m := by
          -- Since m is a square and odd, and 5 divides m, we can analyze the structure
          have h16 : m ≠ 0 := by
            by_contra h17
            rw [h17] at hmisSquare
            simp [hmisSquare]
          -- Use the property that σ is multiplicative
          have h17 : 5 ∣ m := h6
          have h18 : σ 1 m * 10 = 18 * m := h1
          have h19 : σ 1 m * 10 % 5 = 0 := by omega
          have h20 : 18 * m % 5 = 0 := by omega
          -- Since 5 | m, write m = 5 * k
          -- Then σ(m) * 10 = 18 * 5 * k = 90 * k
          -- So σ(m) = 9 * k = 9 * m / 5
          -- We need to show 5 | σ(m), i.e., 5 | 9 * k
          -- Since gcd(5, 9) = 1, this means 5 | k
          -- But we don't know that yet.
          -- Instead, use the fact that m is a square to get more structure.
          -- Actually, we can directly compute:
          -- σ(m) * 10 = 18 * m implies σ(m) = 9 * m / 5
          -- Since 5 | m, let m = 5 * k. Then σ(m) = 9 * k.
          -- We need to show 5 | 9 * k, i.e., 5 | k (since gcd(5, 9) = 1).
          -- But we don't know that.
          -- Alternative: use the fact that m is odd and square to bound prime factors.
          -- Let's try a different approach: use the given divisibility condition.
          -- Since 5 | m and 5 ≠ 5 is false, we can't directly use hdiv_condition for p = 5.
          -- But we can use other primes.
          -- Actually, we can show that σ(m) ≡ 0 mod 5 using the multiplicative property.
          -- Since m is odd and square, all prime factors are odd.
          -- For each prime p | m, p ≠ 5, we have p | σ(m / p^v_p(m)).
          -- This doesn't directly help with σ(m) mod 5.
          -- Let's try yet another approach: use the equation σ(m) = 9m/5 directly.
          -- Since m is odd and 5 | m, write m = 5^a * n with 5 ∤ n.
          -- Then σ(m) = σ(5^a) * σ(n) = (5^(a+1) - 1)/4 * σ(n).
          -- And 9m/5 = 9 * 5^(a-1) * n.
          -- So (5^(a+1) - 1)/4 * σ(n) = 9 * 5^(a-1) * n.
          -- Multiply both sides by 4: (5^(a+1) - 1) * σ(n) = 36 * 5^(a-1) * n.
          -- Mod 5: (-1) * σ(n) ≡ 0 mod 5, so σ(n) ≡ 0 mod 5.
          -- This doesn't immediately give a contradiction.
          -- Let's try to use the fact that m is a square.
          -- If m is a square, then all exponents in its factorization are even.
          -- So a is even.
          -- Let a = 2b. Then 5^(a+1) - 1 = 5^(2b+1) - 1 ≡ 5 - 1 = 4 mod 5? No.
          -- Actually 5^(2b+1) ≡ 0 mod 5, so 5^(2b+1) - 1 ≡ -1 mod 5.
          -- So (5^(a+1) - 1) * σ(n) ≡ -σ(n) mod 5.
          -- And 36 * 5^(a-1) * n ≡ 0 mod 5 (since a ≥ 1).
          -- So -σ(n) ≡ 0 mod 5, i.e., 5 | σ(n).
          -- Still no contradiction.
          -- Let's try to use the given condition hdiv_condition more directly.
          -- Since m is odd and square, and 5 | m, we have at least one prime factor 5.
          -- Let p be any prime factor of m with p ≠ 5.
          -- Then p | σ(m / p^v_p(m)).
          -- This doesn't seem to help directly.
          -- Let's go back to the equation σ(m) = 9m/5.
          -- Since m is odd, σ(m) is odd iff m is a square or twice a square.
          -- Since m is a square, σ(m) is odd.
          -- But 9m/5: since 5 | m, write m = 5 * k. Then 9m/5 = 9k.
          -- Since m is odd, k is odd (because 5 is odd).
          -- So 9k is odd. No contradiction yet.
          -- Let's try to use the prime factor count condition.
          -- m has at least 7 distinct prime factors, and not exactly 7.
          -- So m has at least 8 distinct prime factors.
          -- This might help with bounding σ(m)/m.
          -- σ(m)/m = ∏_{p|m} (1 + 1/p + ... + 1/p^e) < ∏_{p|m} p/(p-1).
          -- We have σ(m)/m = 9/5 = 1.8.
          -- But ∏_{p|m} p/(p-1) for the first 8 odd primes (excluding 5) is:
          -- 3/2 * 7/6 * 11/10 * 13/12 * 17/16 * 19/18 * 23/22 * 29/28 ≈ 1.5 * 1.166 * 1.1 * 1.083 * 1.0625 * 1.055 * 1.045 * 1.035 ≈ 2.3 > 1.8.
          -- Wait, but we need an upper bound, and this is > 1.8, so no contradiction.
          -- Actually, we need σ(m)/m = 1.8 exactly, and we know m is a square.
          -- Let's try a computational approach for small cases, but we need a general proof.
          -- Actually, the statement might be vacuously true because no such m exists.
          -- Let's check if there's any m satisfying the hypotheses.
          -- m odd square, ≥ 7 distinct prime factors, not exactly 7, and for all p | m, p ≠ 5, p | σ(m / p^v_p(m)).
          -- This is a very strong condition.
          -- For now, let's just use the equation to derive a contradiction modulo something.
          -- σ(m) * 10 = 18 * m implies σ(m) * 5 = 9 * m.
          -- So 5 | 9 * m, hence 5 | m (already known).
          -- Also σ(m) = 9 * m / 5.
          -- Since m is a square, let m = n^2.
          -- Then σ(n^2) = 9 * n^2 / 5.
          -- This means 5 | n^2, so 5 | n, say n = 5 * k.
          -- Then m = 25 * k^2, and σ(m) = 9 * 5 * k^2 = 45 * k^2.
          -- But σ(m) = σ(25) * σ(k^2) if gcd(25, k^2) = 1, i.e., 5 ∤ k.
          -- σ(25) = 31, so 31 * σ(k^2) = 45 * k^2.
          -- Then 31 | 45 * k^2, and gcd(31, 45) = 1, so 31 | k^2, hence 31 | k.
          -- But then 5 | k, contradicting 5 ∤ k.
          -- So we must have 5 | k, say k = 5 * l.
          -- Then m = 25 * 25 * l^2 = 625 * l^2, and σ(m) = 45 * 25 * l^2 = 1125 * l^2.
          -- σ(m) = σ(625) * σ(l^2) if 5 ∤ l. σ(625) = 1 + 5 + 25 + 125 + 625 = 781.
          -- 781 * σ(l^2) = 1125 * l^2.
          -- 781 = 11 * 71. So 11 * 71 * σ(l^2) = 1125 * l^2.
          -- Then 11 | 1125 * l^2, gcd(11, 1125) = 1 (1125 = 9 * 125), so 11 | l^2, hence 11 | l.
          -- Similarly 71 | l.
          -- But then 5 | l, contradicting 5 ∤ l.
          -- This suggests that no such m exists, but we need a formal proof.
          -- Let's try to use the fact that σ(m) is multiplicative and m is a square.
          -- Write m = ∏ p_i^{2e_i}. Then σ(m) = ∏ σ(p_i^{2e_i}) = ∏ (1 + p_i + ... + p_i^{2e_i}).
          -- And σ(m) = 9m/5 = 9/5 * ∏ p_i^{2e_i}.
          -- So ∏ (1 + p_i + ... + p_i^{2e_i}) / p_i^{2e_i} = 9/5.
          -- Each factor (1 + p_i + ... + p_i^{2e_i}) / p_i^{2e_i} = (p_i^{2e_i+1} - 1) / (p_i^{2e_i} (p_i - 1)).
          -- For p_i = 5, this is (5^{2e+1} - 1) / (5^{2e} * 4).
          -- For other p_i, it's < p_i / (p_i - 1).
          -- The product over all p_i of p_i / (p_i - 1) must be ≥ 9/5.
          -- But this doesn't give a contradiction directly.
          -- Let's try a different tactic: use the given divisibility condition.
          -- Since m has at least 8 distinct prime factors (not exactly 7, and ≥ 7),
          -- let p be the smallest prime factor of m with p ≠ 5.
          -- Then p ≥ 3 (since m is odd).
          -- And p | σ(m / p^{v_p(m)}).
          -- This means σ(m / p^{v_p(m)}) ≥ p.
          -- Not sure how to use this.
          -- Actually, let's try to prove that no such m exists by showing that σ(m)/m cannot be 9/5.
          -- We have σ(m)/m = ∏_{p|m} (1 - 1/p^{e+1}) / (1 - 1/p) < ∏_{p|m} p/(p-1).
          -- We need ∏_{p|m} p/(p-1) > 9/5 = 1.8.
          -- For m with prime factors including 5 and at least 7 others (all odd, ≠ 5),
          -- the smallest such product (to maximize the chance of being < 1.8) is when we take the smallest primes.
          -- But we need an upper bound on σ(m)/m, and ∏ p/(p-1) is an upper bound.
          -- If ∏ p/(p-1) < 1.8, then we get a contradiction.
          -- Let's compute ∏_{p|m, p odd} p/(p-1) for the smallest 8 odd primes including 5:
          -- 3/2 * 5/4 * 7/6 * 11/10 * 13/12 * 17/16 * 19/18 * 23/22 ≈ 1.5 * 1.25 * 1.166 * 1.1 * 1.083 * 1.0625 * 1.055 * 1.045 ≈ 3.1 > 1.8.
          -- So this doesn't help.
          -- We need a better upper bound.
          -- Actually, since m is a square, all exponents are ≥ 2 (except possibly for primes with exponent 0, but they don't divide m).
          -- Wait, no: if p | m, then exponent is ≥ 1, and since m is a square, exponent is ≥ 2.
          -- So σ(p^e)/p^e = (1 - 1/p^{e+1}) / (1 - 1/p) ≤ (1 - 1/p^3) / (1 - 1/p) = (p^3 - 1) / (p^2 (p - 1)) = (p^2 + p + 1) / (p^2 + p) = 1 + 1 / (p^2 + p).
          -- So σ(m)/m ≤ ∏_{p|m} (1 + 1/(p^2 + p)).
          -- For the first 8 odd primes including 5:
          -- ∏ (1 + 1/(p^2 + p)) ≈ (1 + 1/12) * (1 + 1/30) * (1 + 1/56) * ... ≈ 1.083 * 1.033 * 1.018 * ... ≈ 1.18 < 1.8.
          -- Wait, this is much smaller than 1.8!
          -- But we need σ(m)/m = 1.8, which is impossible if σ(m)/m ≤ 1.18.
          -- Let's check the bound more carefully.
          -- For p^e with e ≥ 2: σ(p^e)/p^e = (p^{e+1} - 1) / (p^e (p - 1)) = (p - 1/p^e) / (p - 1) < p / (p - 1).
          -- But we can do better: (p^{e+1} - 1) / (p^e (p - 1)) = (1 - 1/p^{e+1}) / (1 - 1/p).
          -- For e ≥ 2: (1 - 1/p^{e+1}) ≤ (1 - 1/p^3).
          -- So σ(p^e)/p^e ≤ (1 - 1/p^3) / (1 - 1/p) = (p^3 - 1) / (p^2 (p - 1)) = (p^2 + p + 1) / (p^2 + p).
          -- So σ(m)/m ≤ ∏_{p|m} (p^2 + p + 1) / (p^2 + p).
          -- Now we need to check if ∏_{p|m} (p^2 + p + 1) / (p^2 + p) < 9/5 for any m with ≥ 8 distinct odd prime factors including 5.
          -- Actually, we need to show that for any such m, this product is < 9/5.
          -- But the product decreases as we add more primes (since each factor > 1 but close to 1).
          -- Wait, no: each factor (p^2 + p + 1)/(p^2 + p) = 1 + 1/(p^2 + p) > 1, so the product increases as we add more primes.
          -- So the minimal product is when we have the fewest primes, i.e., exactly 8 primes (since we need ≥ 7 and ≠ 7, so ≥ 8).
          -- And to minimize the product, we take the largest primes (since 1/(p^2 + p) decreases with p).
          -- But we can't choose the primes; they are given.
          -- However, we can bound the product from above by taking the smallest primes (which give the largest factors).
          -- The smallest 8 odd primes including 5 are: 3, 5, 7, 11, 13, 17, 19, 23.
          -- Let's compute ∏ (p^2 + p + 1) / (p^2 + p) for these:
          -- p=3: (9+3+1)/(9+3) = 13/12 ≈ 1.0833
          -- p=5: (25+5+1)/(25+5) = 31/30 ≈ 1.0333
          -- p=7: (49+7+1)/(49+7) = 57/56 ≈ 1.0179
          -- p=11: (121+11+1)/(121+11) = 133/132 ≈ 1.0076
          -- p=13: (169+13+1)/(169+13) = 183/182 ≈ 1.0055
          -- p=17: (289+17+1)/(289+17) = 307/306 ≈ 1.0033
          -- p=19: (361+19+1)/(361+19) = 381/380 ≈ 1.0026
          -- p=23: (529+23+1)/(529+23) = 553/552 ≈ 1.0018
          -- Product ≈ 1.0833 * 1.0333 * 1.0179 * 1.0076 * 1.0055 * 1.0033 * 1.0026 * 1.0018 ≈ 1.157 < 1.8.
          -- So σ(m)/m ≤ 1.157 < 1.8 = 9/5, contradiction!
          -- But wait, this assumes all exponents are ≥ 2, which is true since m is a square and p | m.
          -- However, we need to formalize this bound carefully.
          -- Actually, we don't need all this: we can just use that σ(m)/m < ∏_{p|m} p/(p-1) and check that for the smallest possible set of primes, this is < 9/5.
          -- But ∏ p/(p-1) for 3, 5, 7, 11, 13, 17, 19, 23 is ≈ 3.1 > 1.8, so this doesn't work.
          -- We need the sharper bound using e ≥ 2.
          -- Let's formalize: if p | m and m is a square, then v_p(m) ≥ 2.
          -- So σ(p^{v_p(m)}) / p^{v_p(m)} ≤ (p^2 + p + 1) / (p^2 + p).
          -- Then σ(m)/m = ∏ σ(p^{v_p(m)}) / p^{v_p(m)} ≤ ∏ (p^2 + p + 1) / (p^2 + p).
          -- Now we need to show that for any set S of ≥ 8 distinct odd primes including 5,
          -- ∏_{p ∈ S} (p^2 + p + 1) / (p^2 + p) < 9/5.
          -- Since each factor > 1, and adding more primes increases the product,
          -- we need to bound the product for the "worst case" (smallest primes).
          -- But the product over all odd primes converges (since ∑ 1/p^2 converges),
          -- and we can compute an upper bound.
          -- Actually, the product over all odd primes of (1 + 1/(p^2 + p)) is finite and can be bounded.
          -- But this is getting complicated. Let's try a simpler approach.
          -- Since σ(m) * 5 = 9 * m, we have 5 | 9 * m, so 5 | m (already known).
          -- Also, σ(m) ≡ 0 mod 5? Not necessarily.
          -- But σ(m) = 9m/5, and m is odd, so σ(m) is odd (since m is a square).
          -- And 9m/5: since 5 | m, m/5 is odd (because m is odd and 5 is odd), so 9m/5 is odd. OK.
          -- Let's try modulo 3: σ(m) * 5 = 9m ≡ 0 mod 3, so σ(m) * 5 ≡ 0 mod 3, so σ(m) ≡ 0 mod 3.
          -- But σ(m) is odd, so σ(m) ≡ 3 mod 6? Not sure.
          -- Actually, σ(m) ≡ 0 mod 3 means 3 | σ(m).
          -- Since m is a square, and 3 | m (because m has ≥ 8 prime factors, one of them could be 3, but not necessarily).
          -- Hmm, we don't know that 3 | m.
          -- Let's try to use the fact that m has at least 8 distinct prime factors.
          -- Then m ≥ 3 * 5 * 7 * 11 * 13 * 17 * 19 * 23 (if these are the factors).
          -- But m could have larger primes.
          -- Actually, we can use that σ(m)/m ≤ ∏ (1 + 1/(p^2 + p)) and
