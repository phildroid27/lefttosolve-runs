import FormalConjectures.ErdosProblems.«398»

theorem OMA.solution : type_of% @Erdos398.erdos_398 := by
  classical
  apply Set.ext
  intro n
  simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro h
    have h₁ : ∃ m, n ! + 1 = m ^ 2 := h
    rcases h₁ with ⟨m, hm⟩
    have h₂ : n = 4 ∨ n = 5 ∨ n = 7 := by
      have h₃ : n ≤ 7 := by
        by_contra h₄
        have h₅ : n ≥ 8 := by omega
        have h₆ : n ! + 1 > 7 ^ 2 := by
          have h₇ : n ! ≥ 8 ! := by
            exact Nat.factorial_le (by omega)
          have h₈ : 8 ! > 7 ^ 2 := by norm_num
          linarith
        have h₉ : m ^ 2 > 7 ^ 2 := by
          nlinarith
        have h₁₀ : m > 7 := by
          nlinarith
        have h₁₁ : m ≤ 7 := by
          have h₁₂ : m ^ 2 ≤ 7 ^ 2 := by
            nlinarith
          nlinarith
        omega
      interval_cases n <;> norm_num at h₁ ⊢ <;>
        (try omega) <;>
        (try {
          have h₁₃ : m ≤ 7 := by
            nlinarith
          interval_cases m <;> norm_num at h₁ ⊢ <;> omega
        }) <;>
        (try {
          have h₁₃ : m ≤ 7 := by
            nlinarith
          interval_cases m <;> norm_num at h₁ ⊢ <;> omega
        })
    rcases h₂ with (rfl | rfl | rfl) <;> norm_num at h₁ ⊢ <;>
      (try { use 5; norm_num }) <;>
      (try { use 11; norm_num }) <;>
      (try { use 29; norm_num })
  · intro h
    rcases h with (rfl | rfl | rfl)
    · -- Case n = 4
      use 5
      <;> norm_num [Nat.factorial]
    · -- Case n = 5
      use 11
      <;> norm_num [Nat.factorial]
    · -- Case n = 7
      use 29
      <;> norm_num [Nat.factorial]
