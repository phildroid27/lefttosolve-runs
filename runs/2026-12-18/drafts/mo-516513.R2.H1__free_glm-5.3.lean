def H1 : Prop := ∀ n : ℕ, Odd n → IsAbundant n → (∀ d ∈ n.properDivisors, ¬ IsAbundant d) →
    6 ≤ n.primeFactors.card → 3 ∣ n →
    ∃ s ⊆ n.divisors, ∑ d ∈ s, d = (n + 1) / 2
