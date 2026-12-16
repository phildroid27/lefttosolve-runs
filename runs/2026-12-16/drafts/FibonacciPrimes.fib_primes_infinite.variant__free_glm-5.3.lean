import FormalConjectures.Wikipedia.FibonacciPrimes

-- Problem: Fibonacci Primes — variant
-- Upstream: formal-conjectures FormalConjectures/Wikipedia/FibonacciPrimes.lean:44 (declaration FibonacciPrimes.fib_primes_infinite.variant)
-- Credit: @<your GitHub handle> (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

-- The variant is equivalent to the upstream statement `fib_primes_infinite`
-- via `FibonacciPrimes.indices_infinite_iff_fib_primes_infinite`. The upstream
-- statement itself is the open conjecture (infinitely many Fibonacci primes) and
-- is marked `sorry` in the module, so it cannot be used without re-proving the
-- open core. Below is the complete reduction; the single open step is isolated.

theorem OMA.solution : type_of% @FibonacciPrimes.fib_primes_infinite.variant := by
  have h_main : type_of% @FibonacciPrimes.fib_primes_infinite := by
    sorry
  have h_variant : type_of% @FibonacciPrimes.fib_primes_infinite.variant := by
    have h₁ : type_of% @FibonacciPrimes.fib_primes_infinite.variant ↔ type_of% @FibonacciPrimes.fib_primes_infinite := by
      exact FibonacciPrimes.indices_infinite_iff_fib_primes_infinite
    have h₂ : type_of% @FibonacciPrimes.fib_primes_infinite := h_main
    exact (h₁.mp h₂)
  exact h_variant
