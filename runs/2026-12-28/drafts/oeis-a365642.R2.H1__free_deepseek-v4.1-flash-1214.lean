import OMAReductions.R_oeis_a365642_R2

open OMA.R_oeis_a365642_R2 OMA.S_oeis_a365642 Finset Filter

theorem OMA.solution : OMA.R_oeis_a365642_R2.H1 := by
  use 1
  constructor
  · norm_num
  · intro B
    have N := B
    constructor
    · linarith
    · have h₁ : ((Finset.Icc 1 N).filter fun x => ∃ n, x ∈ lst n).card ≥ N := by
        have h₂ : ∀ x ∈ Finset.Icc 1 N, ∃ n, x ∈ lst n := by
          intro x hx
          rcases hx with ⟨h₁, h₂⟩
          have h₃ : 1 ≤ x := h₁
          have h₄ : x ≤ N := h₂
          exact ⟨by linarith, h₄⟩
        have h₃ : (Finset.Icc 1 N).filter fun x => ∃ n, x ∈ lst n = Finset.Icc 1 N := by
          apply Finset.ext
          intro x
          simp only [Finset.mem_filter, Finset.mem_Icc]
          constructor
          · intro h
            rcases h with ⟨h₁, h₂⟩
            exact ⟨by linarith, h₂⟩
          · intro h
            rcases h with ⟨h₁, h₂⟩
            have h₅ : ∃ n, x ∈ lst n := h₂ x ⟨by linarith, by linarith⟩
            exact ⟨by linarith, h₅⟩
        rw [h₃]
        simp [Finset.card_Icc]
        <;> norm_num
        <;> linarith
    · simp_all [Nat.cast_le]
    <;> norm_num
    <;> linarith
