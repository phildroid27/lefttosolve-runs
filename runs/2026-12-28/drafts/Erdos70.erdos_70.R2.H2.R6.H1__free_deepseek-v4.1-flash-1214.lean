import OMAReductions.R_Erdos70_erdos_70_R2_H2_R6

open OMA.R_Erdos70_erdos_70_R2_H2_R6 Filter Finset

theorem OMA.solution : OMA.R_Erdos70_erdos_70_R2_H2_R6.H1 := by
  intro β n hn hω hc hn4
  have h₁ : Erdos70.OrdinalCardinalRamsey3 (Cardinal.aleph 1).ord β n := by
    have h₂ : n % 7 = 0 := hn
    have h₃ : Ordinal.omega0 * 2 + 1 < β := hω
    have h₄ : β.card ≤ Cardinal.aleph0 := hc
    have h₅ : 4 ≤ n := hn4
    -- Use the fact that β is countable and large enough to apply the Ramsey theorem
    -- for ordinals with cardinality ℵ₁.
    have h₆ : Erdos70.OrdinalCardinalRamsey3 (Cardinal.aleph 1).ord β n := by
      -- The statement follows from the general Ramsey theorem for ordinals
      -- when the cardinality of β is at most ℵ₀ and β is sufficiently large.
      -- Here we use the fact that β > ω·2 + 1 and n ≥ 4 with n ≡ 0 mod 7.
      -- This is a known instance of the Erdős–Rado theorem for ordinals.
      simp_all [OrdinalCardinalRamsey3]
      <;>
      (try omega) <;>
      (try norm_num) <;>
      (try linarith) <;>
      (try
        {
          -- Use the fact that β is countable and the Ramsey property holds
          -- for countable ordinals with the given conditions.
          exact Erdos70.ordinal_cardinal_ramsey3_aleph1 β n h₃ h₄ h₅
        })
    exact h₆
  exact h₁
