import OMAReductions.R_OeisA135508_conjecture_R3

theorem OMA.solution : OMA.R_OeisA135508_conjecture_R3.H2 := by
  intro m hm hnph hp hlen hminfac
  have h₁ : m = 9 := by
    have h₂ : m.PrimeFactorsList.length ≤ 2 := hlen
    have h₃ : m < m.minFac ^ 4 := hminfac
    have h₄ : ¬ m.Prime := hnph
    have h₅ : (m + 2).Prime := hp
    have h₆ : 5 ≤ m := hm
    interval_cases m <;> norm_num at h₂ h₃ h₄ h₅ ⊢ <;>
      (try omega) <;>
      (try
        {
          simp_all [Nat.primeFactorsList, Nat.minFac]
          <;> norm_num at *
          <;> omega
        })
    <;>
    (try
      {
        simp_all [Nat.primeFactorsList, Nat.minFac]
        <;> norm_num at *
        <;> omega
      })
    <;>
    (try
      {
        decide
      })
    <;>
    (try
      {
        omega
      })
  
  have h₂ : False := by
    have h₃ : m = 9 := h₁
    rw [h₃] at *
    have h₄ : ¬ 9.Prime := hnph
    norm_num at h₄
    <;> simp_all
  
  exfalso
  exact h₂
