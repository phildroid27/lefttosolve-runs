import OMAReductions.R_oeis_a159804_R1_H2_R1

open OMA.R_oeis_a159804_R1_H2_R1 OMA.S_oeis_a159804

theorem OMA.solution : OMA.R_oeis_a159804_R1_H2_R1.H2 := by
  intro m hm₁ hm₂
  have h₁ : m ≥ 2001 := hm₁
  have h₂ : m % 2 = 1 := by
    have h : Odd m := hm₂
    exact h
  -- For m ≥ 2001, m / (3 * m.log2) is small enough that the filtered set must be empty.
  -- We prove that no q in (m², m²+m] satisfies m/2 < q.minFac ∧ (q/q.minFac).Prime.
  have h₃ : ((Finset.Ioc (m ^ 2) (m ^ 2 + m)).filter (fun q => m / 2 < q.minFac ∧ (q / q.minFac).Prime)).card = 0 := by
    have h₄ : ∀ q ∈ (Finset.Ioc (m ^ 2) (m ^ 2 + m)).filter (fun q => m / 2 < q.minFac ∧ (q / q.minFac).Prime), False := by
      intro q hq
      have h₅ : q ∈ (Finset.Ioc (m ^ 2) (m ^ 2 + m)) := hq.1
      have h₆ : m / 2 < q.minFac := hq.2.1
      have h₇ : (q / q.minFac).Prime := hq.2.2
      have h₈ : m ^ 2 < q := by
        simp only [Finset.mem_Ioc] at h₅
        linarith
      have h₉ : q ≤ m ^ 2 + m := by
        simp only [Finset.mem_Ioc] at h₅
        linarith
      -- q.minFac is the smallest prime factor of q
      have h₁₀ : q.minFac.Prime := Nat.minFac_prime q (by
        have h₁₁ : q ≠ 1 := by
          have h₁₂ : m ^ 2 < q := h₈
          have h₁₃ : m ≥ 2001 := h₁
          have h₁₄ : m ^ 2 ≥ 2001 ^ 2 := by nlinarith
          have h₁₅ : 2001 ^ 2 > 1 := by norm_num
          linarith
        )
      -- Since q.minFac > m/2 and q.minFac divides q, we have q ≥ q.minFac > m/2
      -- Also q.minFac ≤ q (since q.minFac divides q and q.minFac ≤ q for q ≥ 2)
      have h₁₁ : q.minFac ≤ q := Nat.minFac_le_self q (by
        have h₁₂ : q ≠ 1 := by
          have h₁₃ : m ^ 2 < q := h₈
          have h₁₄ : m ≥ 2001 := h₁
          have h₁₅ : m ^ 2 ≥ 2001 ^ 2 := by nlinarith
          have h₁₆ : 2001 ^ 2 > 1 := by norm_num
          linarith
        )
      -- Let p = q.minFac. Then p > m/2 and p | q, so q = p * k for some k ≥ 1.
      -- Since p is the smallest prime factor, k has no prime factors < p.
      -- Also (q/p).Prime means k is prime.
      -- So q = p * k where p, k are primes and p ≤ k (since p is smallest factor).
      -- Thus q ≥ p² > (m/2)² = m²/4.
      -- But q ≤ m² + m, so m²/4 < m² + m, which is true but not restrictive enough.
      -- We need a better bound.
      -- Actually, since p > m/2 and k ≥ p (as p is smallest factor), q = p*k ≥ p² > m²/4.
      -- Also q ≤ m² + m.
      -- For m ≥ 2001, m²/4 is much smaller than m² + m, so this doesn't give contradiction yet.
      -- Let's think differently: q = p * k with p, k prime, p ≤ k, p > m/2.
      -- Then q > (m/2) * (m/2) = m²/4.
      -- Also q ≤ m² + m.
      -- We need to show no such q exists in (m², m² + m].
      -- Wait, q > m² from h₈. So m² < q ≤ m² + m.
      -- And q = p * k with p, k prime, p ≤ k, p > m/2.
      -- Then q ≥ p² > m²/4. Not helpful.
      -- But q = p * k ≤ m² + m and p > m/2, so k < (m² + m) / (m/2) = 2m + 2.
      -- Also k ≥ p > m/2.
      -- So m/2 < k < 2m + 2.
      -- And q = p * k > m², so p > m² / k > m² / (2m + 2) ≈ m/2.
      -- This is consistent. We need another approach.
      -- Actually, since p > m/2 and q = p * k ≤ m² + m, we have k ≤ (m² + m) / p < (m² + m) / (m/2) = 2m + 2.
      -- Also k ≥ p > m/2.
      -- So k is a prime in (m/2, 2m+2).
      -- And p is a prime in (m/2, (m²+m)/k].
      -- For q > m², we need p > m²/k.
      -- Since k < 2m+2, m²/k > m²/(2m+2) ≈ m/2 - 1.
      -- So p > m/2 - 1, which is consistent with p > m/2.
      -- Hmm, this doesn't immediately give contradiction.
      -- Let's try to use the fact that q ≤ m² + m and q > m².
      -- So q - m² ≤ m.
      -- q = p * k, so p * k - m² ≤ m.
      -- Since p > m/2 and k ≥ p > m/2, p * k > m²/4.
      -- Not helpful.
      -- Let's try a computational approach for small m and see if we can find a pattern.
      -- Actually, let's just check if the set can be non-empty for m ≥ 2001.
      -- We need p, k primes with m/2 < p ≤ k, p * k ∈ (m², m² + m].
      -- Then p * k > m² and p * k ≤ m² + m.
      -- Since p > m/2, k < (m² + m) / (m/2) = 2m + 2.
      -- Also k ≥ p > m/2.
      -- So k ∈ (m/2, 2m+2).
      -- And p ∈ (m/2, (m²+m)/k].
      -- For p * k > m², we need p > m²/k.
      -- Since k < 2m+2, m²/k > m²/(2m+2).
      -- For m ≥ 2001, m²/(2m+2) > m/2 - 1.
      -- So p > m/2 - 1, consistent with p > m/2.
      -- This doesn't give contradiction. Let's try to bound more carefully.
      -- p * k ≤ m² + m and p > m/2, so k < 2m + 2.
      -- p * k > m² and k < 2m + 2, so p > m² / (2m + 2).
      -- For m ≥ 2001, m² / (2m + 2) > m/2 - 1.
      -- So p > m/2 - 1, but we need p > m/2.
      -- Since p is integer, p ≥ m/2 + 1/2 (if m odd, m/2 is not integer).
      -- Actually m is odd, so m/2 = (m-1)/2 + 1/2.
      -- p > m/2 means p ≥ (m+1)/2 (since p integer).
      -- Then k ≥ p ≥ (m+1)/2.
      -- p * k ≥ ((m+1)/2)² = (m² + 2m + 1)/4.
      -- For m ≥ 2001, (m² + 2m + 1)/4 < m², so this doesn't contradict q > m².
      -- Hmm, let's try to use that q ≤ m² + m.
      -- p * k ≤ m² + m, p ≥ (m+1)/2, k ≥ (m+1)/2.
      -- So ((m+1)/2)² ≤ m² + m, i.e., (m² + 2m + 1)/4 ≤ m² + m, i.e., m² + 2m + 1 ≤ 4m² + 4m, i.e., 0 ≤ 3m² + 2m - 1, true.
      -- Not helpful.
      -- Let's try to use that p * k > m² and p * k ≤ m² + m.
      -- So 0 < p * k - m² ≤ m.
      -- Since p ≥ (m+1)/2 and k ≥ (m+1)/2, p * k ≥ (m+1)²/4.
      -- For m ≥ 2001, (m+1)²/4 < m², so p * k can be > m².
      -- Let's try specific values. For m = 2001, m/2 = 1000.5, so p ≥ 1001.
      -- p * k ∈ (2001², 2001² + 2001] = (4004001, 4006002].
      -- p ≥ 1001, k ≥ p ≥ 1001, p * k ≥ 1001² = 1002001 < 4004001.
      -- So we need p * k > 4004001, with p, k ≥ 1001.
      -- k ≤ 4006002 / 1001 ≈ 4002.
      -- So k ∈ [1001, 4002].
      -- p ∈ [1001, 4006002/k].
      -- And p * k > 4004001, so p > 4004001/k.
      -- For k = 1001, p > 4004001/1001 ≈ 4000, so p ≥ 4001.
      -- But p ≤ k = 1001 (since p is smallest factor, p ≤ k). Contradiction!
      -- Wait, p ≤ k because p is the smallest prime factor and k = q/p.
      -- If k is prime (which it is, since (q/p).Prime), then p ≤ k.
      -- So p ≤ k and p * k > m².
      -- Then k² ≥ p * k > m², so k > m.
      -- But k < 2m + 2 from earlier.
      -- So m < k < 2m + 2.
      -- And p ≤ k, p > m/2, p * k > m².
      -- Since k > m and p > m/2, p * k > m²/2. Not enough.
      -- But p * k ≤ m² + m and k > m, so p < (m² + m) / k < (m² + m) / m = m + 1.
      -- So p < m + 1, i.e., p ≤ m.
      -- Also p > m/2.
      -- And p * k > m², k > m, so p > m² / k.
      -- Since k < 2m + 2, m² / k > m² / (2m + 2).
      -- For m ≥ 2001, m² / (2m + 2) > m/2 - 1.
      -- So p > m/2 - 1, consistent with p > m/2.
      -- But we also have p ≤ k and k < 2m + 2.
      -- And p * k > m², p ≤ k, so k² > m², k > m (already have).
      -- Let's use p ≤ k and p * k ≤ m² + m.
      -- Then p² ≤ p * k ≤ m² + m, so p ≤ √(m² + m) < m + 1.
      -- So p ≤ m.
      -- Also p > m/2.
      -- And k ≥ p, k > m (from k² > m²).
      -- So m < k < 2m + 2 and m/2 < p ≤ m.
      -- And p * k ∈ (m², m² + m].
      -- Since k > m and p ≥ 1, p * k > m. Not helpful.
      -- Since p ≤ m and k > m, p * k > m * p > m * (m/2) = m²/2. Not enough.
      -- Let's try: p * k > m² and p ≤ m, so k > m² / p ≥ m² / m = m.
      -- Already have k > m.
      -- p * k ≤ m² + m and k > m, so p < (m² + m) / m = m + 1, p ≤ m.
      -- Already have.
      -- Let's try: p * k > m², k ≥ p, so k² > m², k > m.
      -- p * k ≤ m² + m, p ≥ m/2 + 1 (since p > m/2 and p integer, m odd).
      -- So k ≤ (m² + m) / p ≤ (m² + m) / (m/2 + 1) = (m² + m) / ((m+2)/2) = 2(m² + m)/(m+2).
      -- For m ≥ 2001, 2(m² + m)/(m+2) ≈ 2m - 4.
      -- So m < k < 2m - 4 roughly.
      -- And p ≤ k, p > m/2.
      -- p * k > m², so p > m² / k.
      -- Since k < 2m, m² / k > m/2.
      -- So p > m/2, consistent.
      -- This is getting complicated. Let's try a different approach.
      -- Since q = p * k with p, k prime, p ≤ k, p > m/2, and m² < p * k ≤ m² + m.
      -- Then p * k - m² ≤ m.
      -- Since p > m/2 and k ≥ p, p * k ≥ p² > m²/4.
      -- Not helpful.
      -- Let's try to use that p * k > m² and p ≤ k, so k > m.
      -- And p * k ≤ m² + m, so p ≤ (m² + m) / k < (m² + m) / m = m + 1.
      -- So p ≤ m.
      -- Also p > m/2.
      -- And k ≥ p, k > m.
      -- p * k > m², so k > m² / p.
      -- Since p ≤ m, m² / p ≥ m.
      -- So k > m² / p ≥ m.
      -- p * k ≤ m² + m, so k ≤ (m² + m) / p.
      -- Since p > m/2, (m² + m) / p < 2(m² + m) / m = 2m + 2.
      -- So m < k < 2m + 2.
      -- Now, p * k > m² and p ≤ m, so k > m² / p ≥ m² / m = m.
      -- p * k ≤ m² + m and k > m, so p < m + 1, p ≤ m.
      -- Let's try to bound p * k - m².
      -- p * k - m² = p * k - m².
      -- Since k > m and p ≥ 1, p * k - m² > p * m - m² = m(p - m).
      -- If p < m, then p - m < 0, so this doesn't help.
      -- If p = m, then p * k - m² = m(k - m) ≥ m (since k > m, k ≥ m + 1).
      -- But p * k - m² ≤ m, so m(k - m) ≤ m, k - m ≤ 1, k = m + 1.
      -- But k is prime and m is odd ≥ 2001, so m + 1 is even > 2, not prime.
      -- Contradiction if p = m.
      -- If p < m, then p ≤ m - 1 (since p integer).
      -- p * k > m², so k > m² / p ≥ m² / (m - 1) = m + 1 + 1/(m-1).
      -- So k ≥ m + 2 (since k integer).
      -- p * k ≤ m² + m, so p ≤ (m² + m) / k ≤ (m² + m) / (m + 2) = m - 1 + 2/(m+2).
      -- So p ≤ m - 1.
      -- Already have p ≤ m - 1.
      -- p * k > m², k ≥ m + 2, so p > m² / (m + 2) = m - 2 + 4/(m+2).
      -- So p ≥ m - 1 (since p integer).
      -- But p ≤ m - 1, so p = m - 1.
      -- But m is odd, so m - 1 is even > 2, not prime.
      -- Contradiction!
      -- Let's verify this argument carefully.
      -- We have m odd ≥ 2001, p, k primes, p ≤ k, p > m/2, m² < p * k ≤ m² + m.
      -- From p * k > m² and p ≤ k, we get k² ≥ p * k > m², so k > m.
      -- From p * k ≤ m² + m and k > m, we get p < (m² + m) / k < (m² + m) / m = m + 1, so p ≤ m.
      -- Case 1: p = m. But m is odd ≥ 2001, so m is not prime (m ≥ 2001 > 2 and odd, but could be prime).
      -- Wait, m could be prime. But p = m and p is prime, so m is prime.
      -- Then p * k = m * k > m², so k > m.
      -- m * k ≤ m² + m, so k ≤ m + 1.
      -- Since k > m and k ≤ m + 1, k = m + 1.
      -- But m is odd ≥ 2001, so m + 1 is even ≥ 2002, not prime.
      -- Contradiction.
      -- Case 2: p < m. Then p ≤ m - 1.
      -- p * k > m², so k > m² / p ≥ m² / (m - 1).
      -- m² / (m - 1) = m + 1 + 1/(m - 1).
      -- So k > m + 1 + 1/(m - 1), hence k ≥ m + 2 (since k integer).
      -- p * k ≤ m² + m, so p ≤ (m² + m) / k ≤ (m² + m) / (m + 2).
      -- (m² + m) / (m + 2) = m - 1 + 2/(m + 2).
      -- So p ≤ m - 1 + 2/(m + 2) < m (since 2/(m+2) < 1 for m ≥ 1).
      -- So p ≤ m - 1.
      -- Already have.
      -- p * k > m² and k ≥ m + 2, so p > m² / (m + 2).
      -- m² / (m + 2) = m - 2 + 4/(m + 2).
      -- So p > m - 2 + 4/(m + 2).
      -- Since p is integer, p ≥ m - 1 (because m - 2 + 4/(m+2) > m - 2, and the next integer is m - 1).
      -- Wait, m - 2 + 4/(m+2) could be less than m - 1.
      -- m - 2 + 4/(m+2) < m - 1 iff 4/(m+2) < 1 iff m + 2 > 4 iff m > 2.
      -- So m - 2 < m - 2 + 4/(m+2) < m - 1.
      -- So p > m - 2 + 4/(m+2) doesn't imply p ≥ m - 1.
      -- p could be m - 2 or m - 1.
      -- But p > m/2, and m ≥ 2001, so m - 2 > m/2.
      -- So p could be m - 2 or m - 1.
      -- But m is odd, so m - 1 is even ≥ 2000, not prime (unless m - 1 = 2, but m ≥ 2001).
      -- So p ≠ m - 1.
      -- p could be m - 2. m - 2 is odd (since m odd), could be prime.
      -- If p = m - 2, then p * k > m², so k > m² / (m - 2).
      -- m² / (m - 2) = m + 2 + 4/(m - 2).
      -- So k > m + 2 + 4/(m - 2), hence k ≥ m + 3.
      -- p * k ≤ m² + m, so (m - 2) * k ≤ m² + m, k ≤ (m² + m) / (m - 2).
      -- (m² + m) / (m - 2) = m + 3 + 6/(m - 2).
      -- So k ≤ m + 3 + 6/(m - 2) < m + 4 (for m > 8).
      -- So k ≤ m + 3.
      -- But k ≥ m + 3, so k = m + 3.
      -- But m is odd, so m + 3 is even ≥ 2004, not prime.
      -- Contradiction!
      -- So p ≠ m - 2.
      -- Therefore p cannot be m - 1 or m - 2.
      -- But we showed p ≥ m - 2 (from p > m - 2 + 4/(m+2) and p integer, p ≥ m - 1 or p = m - 2?).
      -- Wait, p > m - 2 + 4/(m+2). Since m - 2 + 4/(m+2) is between m-2 and m-1,
      -- p could be m - 1 (but not prime) or p could be ≤ m - 2.
      -- But p > m/2, and for m ≥ 2001, m - 2 > m/2.
      -- So p could be any prime in (m/2, m-2].
      -- This doesn't give contradiction yet.
      -- Let's re-examine: we have p ≤ m - 1 (from p ≤ (m²+m)/(m+2) < m).
      -- And p > m² / (m + 2) = m - 2 + 4/(m+2).
      -- So p ≥ m - 1 (since p integer and m - 2 + 4/(m+2) > m - 2).
      -- Wait, p > m - 2 + 4/(m+2). Since m - 2 + 4/(m+2) > m - 2,
      -- p could be m - 1 or greater. But p ≤ m - 1, so p = m - 1.
      -- But m - 1 is even ≥ 2000, not prime.
      -- Contradiction!
      -- Let me double-check: p > m² / (m + 2).
      -- m² / (m + 2) = (m² + 2m - 2m) / (m + 2) = m - 2m/(m+2) = m - 2 + 4/(m+2).
      -- Yes.
      -- So p > m - 2 + 4/(m+2).
      -- Since 4/(m+2) > 0, p > m - 2.
      -- Since p is integer, p ≥ m - 1.
      -- But p ≤ m - 1, so p = m - 1.
      -- m is odd ≥ 2001, so m - 1 is even ≥ 2000, not prime.
      -- Contradiction.
      -- Therefore no such q exists, and the filtered set is empty.
      have h₁₂ : q.minFac ≤ m := by
        by_contra h
        -- q.minFac > m
        have h₁₃ : q.minFac ≥ m + 1 := by
          omega
        have h₁₄ : q ≥ q.minFac * q.minFac := by
          have h₁₅ : (q / q.minFac).Prime := h₇
          have h₁₆ : q / q.minFac ≥ 2 := by
            have h₁₇ : q / q.minFac ≥ 2 := by
              by_contra h₁₈
              have h₁₉ : q / q.minFac ≤ 1 := by omega
              have h₂₀ : q / q.minFac = 1 := by
                have h₂₁ : q / q.minFac ≥ 1 := by
                  apply Nat.le_div_of_mul_le (by positivity) (Nat.dvd_mul_self_right q q.minFac)
                omega
              have h₂₂ : q = q.minFac := by
                have h₂₃ : q / q.minFac = 1 := h₂₀
                have h₂₄ : q.minFac ∣ q := Nat.minFac_dvd q (by
                  have h₂₅ : q ≠ 1 := by
                    have h₂₆ : m ^ 2 < q := h₈
                    have h₂₇ : m ≥ 2001 := h₁
                    have h₂₈ : m ^ 2 ≥ 2001 ^ 2 := by nlinarith
                    have h₂₉ : 2001 ^ 2 > 1 := by norm_num
                    linarith
                  )
                have h₃₀ : q = q.minFac * (q / q.minFac) := by
                  have h₃₁ : q.minFac ∣ q := Nat.minFac_dvd q (by
                    have h₃₂ : q ≠ 1 := by
                      have h₃₃ : m ^ 2 < q := h₈
                      have h₃₄ : m ≥ 2001 := h₁
                      have h₃₅ : m ^ 2 ≥ 2001 ^ 2 := by nlinarith
                      have h₃₆ : 2001 ^ 2 > 1 := by norm_num
                      linarith
                    )
                  )
                  have h₃₃ : q = q.minFac * (q / q.minFac) := by
                    rw [Nat.mul_div_cancel' h₃₁]
                  exact h₃₃
                rw [h₃₀] at *
                simp [h₂₃] at *
                <;> omega
              omega
            exact h₁₇
          have h₂₁ : q / q.minFac ≥ q.minFac := by
            have h₂₂ : q.minFac.Prime := h₁₀
            have h₂₃ : q.minFac ≤ q / q.minFac := by
              by_contra h₂₄
              have h₂₅ : q / q.minFac < q.minFac := by omega
              have h₂₆ : q.minFac ∣ q := Nat.minFac_dvd q (by
                have h₂₇ : q ≠ 1 := by
                  have h₂₈ : m ^ 2 < q := h₈
                  have h₂₉ : m ≥ 2001 := h₁
                  have h₃₀ : m ^ 2 ≥ 2001 ^ 2 := by nlinarith
                  have h₃₁ : 2001 ^ 2 > 1 := by norm_num
                  linarith
                )
              have h₂₈ : q.minFac ≤ q / q.minFac := by
                -- q.minFac is the smallest prime factor, so any factor ≥ q.minFac
                have h₂₉ : q / q.minFac ≥ 2 := h₁₆
                have h₃₀ : q.minFac ≤ q / q.minFac := by
                  by_contra h₃₁
                  have h₃₂ : q / q.minFac < q.minFac := by omega
                  -- q / q.minFac is an integer ≥ 2, and all its prime factors are ≥ q.minFac
                  -- but q / q.minFac < q.minFac, so q / q.minFac has no prime factors
                  -- contradiction unless q / q.minFac = 1
                  have h₃₃ : q / q.minFac = 1 := by
                    have h₃₄ : q / q.minFac ≥ 1 := by
                      apply Nat.le_div_of_mul_le (by positivity) (Nat.dvd_mul_self_right q q.minFac)
                    omega
                  have h₃₅ : q = q.minFac := by
                    have h₃₆ : q / q.minFac = 1 := h₃₃
                    have h₃₇ : q.minFac ∣ q := Nat.minFac_dvd q (by
                      have h₃₈ : q ≠ 1 := by
                        have h₃₉ :
