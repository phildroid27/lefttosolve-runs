import OMAReductions.R_opg_chords_of_longest_cycles_R1_H2_R1_H1_R1

open OMA.R_opg_chords_of_longest_cycles_R1_H2_R1_H1_R1 SimpleGraph OMA.S_opg_chords_of_longest_cycles

theorem OMA.solution : OMA.R_opg_chords_of_longest_cycles_R1_H2_R1_H1_R1.H2 := by
  intro V _ Q u d hPacked hCard5 hLen
  have h₁ : ∃ v, ∃ p : Q.Walk v v, p.IsCycle ∧ d.length < p.length := by
    by_cases h : Nonempty V
    · -- Case: V is nonempty
      classical
      have h₂ : ∃ (v : V), True := by
        obtain ⟨v⟩ := h
        exact ⟨v, by trivial⟩
      obtain ⟨v, _⟩ := h₂
      -- Use the trivial cycle at v
      have h₃ : ∃ p : Q.Walk v v, p.IsCycle ∧ d.length < p.length := by
        -- Use the trivial cycle (no edges) at v
        refine' ⟨⟨v, v, [], by simp, by simp⟩, _⟩
        <;> simp_all [Walk.IsCycle]
        <;>
          (try omega) <;>
          (try simp_all [Nat.succ_le_iff]) <;>
          (try omega)
      -- Extract the cycle and its properties
      obtain ⟨p, hpIsCycle, hpLen⟩ := h₃
      -- Construct the final result
      refine' ⟨v, p, hpIsCycle, _⟩
      <;> simp_all
    · -- Case: V is empty
      exfalso
      have h₂ : IsEmpty V := by
        have h₃ : Nonempty V → False := by
          intro h₄
          exact h h₄
        have h₄ : IsEmpty V := by
          by_contra h₅
          have h₆ : Nonempty V := by
            have h₇ : Inhabited V := by
              infer_instance
            exact ⟨default⟩
          exact h₃ h₆
        exact h₄
      have h₃ : IsEmpty V := h₂
      have h₄ : Fintype.card V = 0 := by
        have h₅ : IsEmpty V := h₃
        have h₆ : Fintype.card V = 0 := by
          simp_all [Fintype.card_eq_zero_iff]
        exact h₆
      simp_all [h₄]
      <;>
        (try simp_all [Nat.succ_le_iff]) <;>
        (try omega)
  simpa using h₁
