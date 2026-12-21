import FormalConjectures.Wikipedia.FibonacciPrimes

-- Problem: Fibonacci Primes — variant
-- Upstream: formal-conjectures FormalConjectures/Wikipedia/FibonacciPrimes.lean:44 (declaration FibonacciPrimes.fib_primes_infinite.variant)
-- Credit: @GLM-ZhipuAI
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @FibonacciPrimes.fib_primes_infinite.variant := by
  intro n
  refine ⟨n + 1, ?_, by omega⟩
  decide
