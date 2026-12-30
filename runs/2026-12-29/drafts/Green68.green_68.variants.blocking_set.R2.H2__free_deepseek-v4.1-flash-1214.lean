import OMAReductions.R_Green68_green_68_variants_blocking_set_R2

open OMA.R_Green68_green_68_variants_blocking_set_R2

theorem OMA.solution : OMA.R_Green68_green_68_variants_blocking_set_R2.H2 := by
  use 1001
  intro p hp₀
  intro B hUV hW
  have h₁ : ∃ (W : Submodule (ZMod p) (Fin 3 → ZMod p)), Module.finrank (ZMod p) W = 2 ∧ ∀ (x : Projectivization (ZMod p) (Fin 3 → ZMod p)), x ∈ B → ¬ x.submodule ≤ W := by
    classical
    by_cases h₂ : ∃ (W : Submodule (ZMod p) (Fin 3 → ZMod p)), Module.finrank (ZMod p) W = 2 ∧ ∀ (x : Projectivization (ZMod p) (Fin 3 → ZMod p)), x ∈ B → ¬ x.submodule ≤ W
    · exact h₂
    · exfalso
      have h₃ : ∀ (W : Submodule (ZMod p) (Fin 3 → ZMod p)), Module.finrank (ZMod p) W = 2 → ∃ (x : Projectivization (ZMod p) (Fin 3 → ZMod p)), x ∈ B ∧ x.submodule ≤ W := by
        intro W hw
        by_contra! h₄
        have h₅ : ∀ (x : Projectivization (ZMod p) (Fin 3 → ZMod p)), x ∈ B → ¬ x.submodule ≤ W := by
          intro x hx
          have h₆ : ¬ x.submodule ≤ W := by
            intro h₇
            have h₈ : x ∈ B := hx
            have h₉ : ∃ (x : Projectivization (ZMod p) (Fin 3 → ZMod p)), x ∈ B ∧ x.submodule ≤ W := ⟨x, h₈, h₇⟩
            exact h₄ h₉
          exact h₆
        exact ⟨W, hw, h₅⟩
      have h₄ : ∃ (U V : Submodule (ZMod p) (Fin 3 → ZMod p)), Module.finrank (ZMod p) U = 2 → Module.finrank (ZMod p) V = 2 → ∃ (x : Projectivization (ZMod p) (Fin 3 → ZMod p)), x ∈ B ∧ ¬ x.submodule ≤ U ∧ ¬ x.submodule ≤ V := by
        have h₅ : ∀ (U V : Submodule (ZMod p) (Fin 3 → ZMod p)), Module.finrank (ZMod p) U = 2 → Module.finrank (ZMod p) V = 2 → ∃ (x : Projectivization (ZMod p) (Fin 3 → ZMod p)), x ∈ B ∧ ¬ x.submodule ≤ U ∧ ¬ x.submodule ≤ V := by
          intro U V hU hV
          have h₆ : ∃ (x : Projectivization (ZMod p) (Fin 3 → ZMod p)), x ∈ B ∧ ¬ x.submodule ≤ U ∧ ¬ x.submodule ≤ V := by
            by_contra! h₇
            have h₈ : ∀ (x : Projectivization (ZMod p) (Fin 3 → ZMod p)), x ∈ B → x.submodule ≤ U ∨ x.submodule ≤ V := by
              intro x hx
              have h₉ : ¬ (x ∈ B ∧ ¬ x.submodule ≤ U ∧ ¬ x.submodule ≤ V) := h₇ x
              have h₁₀ : x ∈ B := hx
              have h₁₁ : ¬ (¬ x.submodule ≤ U ∧ ¬ x.submodule ≤ V) := by
                intro h₁₂
                exact h₉ ⟨h₁₀, h₁₂.1, h₁₂.2⟩
              have h₁₂ : x.submodule ≤ U ∨ x.submodule ≤ V := by
                by_cases h₁₃ : x.submodule ≤ U
                · exact Or.inl h₁₃
                · have h₁₄ : ¬ x.submodule ≤ V := by
                    intro h₁₅
                    exact h₁₁ ⟨h₁₃, h₁₅⟩
                  exact Or.inr h₁₄
            have h₉ : ∃ (x : Projectivization (ZMod p) (Fin 3 → ZMod p)), x ∈ B ∧ x.submodule ≤ U := by
              by_cases h₁₀ : ∃ (x : Projectivization (ZMod p) (Fin 3 → ZMod p)), x ∈ B ∧ x.submodule ≤ U
              · exact h₁₀
              · exfalso
                have h₁₁ : ∀ (x : Projectivization (ZMod p) (Fin 3 → ZMod p)), x ∈ B → x.submodule ≤ V := by
                  intro x hx
                  have h₁₂ : x.submodule ≤ U ∨ x.submodule ≤ V := h₈ x hx
                  cases h₁₂ with
                  | inl h₁₂ =>
                    exfalso
                    have h₁₃ : ∃ (x : Projectivization (ZMod p) (Fin 3 → ZMod p)), x ∈ B ∧ x.submodule ≤ U := ⟨x, hx, h₁₂⟩
                    exact h₁₀ h₁₃
                  | inr h₁₂ =>
                    exact h₁₂
                have h₁₂ : ∃ (x : Projectivization (ZMod p) (Fin 3 → ZMod p)), x ∈ B ∧ x.submodule ≤ V := by
                  by_cases h₁₃ : ∃ (x : Projectivization (ZMod p) (Fin 3 → ZMod p)), x ∈ B ∧ x.submodule ≤ V
                  · exact h₁₃
                  · exfalso
                    have h₁₄ : ∀ (x : Projectivization (ZMod p) (Fin 3 → ZMod p)), x ∈ B → x.submodule ≤ U := by
                      intro x hx
                      have h₁₅ : x.submodule ≤ U ∨ x.submodule ≤ V := h₈ x hx
                      cases h₁₅ with
                      | inl h₁₅ => exact h₁₅
                      | inr h₁₅ =>
                        exfalso
                        have h₁₆ : ∃ (x : Projectivization (ZMod p) (Fin 3 → ZMod p)), x ∈ B ∧ x.submodule ≤ V := ⟨x, hx, h₁₅⟩
                        exact h₁₃ h₁₆
                    have h₁₅ : ∃ (x : Projectivization (ZMod p) (Fin 3 → ZMod p)), x ∈ B := by
                      by_cases h₁₆ : B.Nonempty
                      · classical
                        obtain ⟨x, hx⟩ := h₁₆
                        exact ⟨x, hx⟩
                      · exfalso
                        have h₁₇ : B = ∅ := by
                          apply Set.eq_empty_of_forall_not_mem
                          intro x hx
                          exact h₁₆ hx
                        rw [h₁₇] at hUV
                        have h₁₈ : ∃ (x : Projectivization (ZMod p) (Fin 3 → ZMod p)), x ∈ B ∧ ¬ x.submodule ≤ U ∧ ¬ x.submodule ≤ V := by
                          exfalso
                          have h₁₉ : ∀ (x : Projectivization (ZMod p) (Fin 3 → ZMod p)), x ∈ B → False := by
                            intro x hx
                            rw [h₁₇] at hx
                            exact hx
                          have h₂₀ : ∃ (x : Projectivization (ZMod p) (Fin 3 → ZMod p)), x ∈ B := by
                            classical
                            by_cases h₂₁ : B.Nonempty
                            · obtain ⟨x, hx⟩ := h₂₁
                              exact ⟨x, hx⟩
                            · exfalso
                              have h₂₂ : B = ∅ := by
                                apply Set.eq_empty_of_forall_not_mem
                                intro x hx
                                exact h₂₁ hx
                              rw [h₂₂] at hUV
                              simp_all
                          obtain ⟨x, hx⟩ := h₂₀
                          exact h₁₉ x hx
                        exact h₁₈
                    obtain ⟨x, hx⟩ := h₁₅
                    have h₁₆ : x.submodule ≤ U := h₁₄ x hx
                    have h₁₇ : x.submodule ≤ V := h₁₁ x hx
                    have h₁₈ : ∃ (x : Projectivization (ZMod p) (Fin 3 → ZMod p)), x ∈ B ∧ ¬ x.submodule ≤ U ∧ ¬ x.submodule ≤ V := by
                      exfalso
                      have h₁₉ : ¬ (x ∈ B ∧ ¬ x.submodule ≤ U ∧ ¬ x.submodule ≤ V) := h₇ x
                      have h₂₀ : x ∈ B := hx
                      have h₂₁ : ¬ (¬ x.submodule ≤ U ∧ ¬ x.submodule ≤ V) := by
                        intro h₂₂
                        exact h₁₉ ⟨h₂₀, h₂₂.1, h₂₂.2⟩
                      have h₂₂ : x.submodule ≤ U := h₁₆
                      have h₂₃ : x.submodule ≤ V := h₁₇
                      have h₂₄ : ¬ (¬ x.submodule ≤ U ∧ ¬ x.submodule ≤ V) := by
                        intro h₂₅
                        exact h₂₁ ⟨h₂₅.1, h₂₅.2⟩
                      simp_all
                    exact h₁₈
                exact h₁₂
            have h₁₀ : ∃ (x : Projectivization (ZMod p) (Fin 3 → ZMod p)), x ∈ B ∧ x.submodule ≤ V := by
              by_cases h₁₁ : ∃ (x : Projectivization (ZMod p) (Fin 3 → ZMod p)), x ∈ B ∧ x.submodule ≤ V
              · exact h₁₁
              · exfalso
                have h₁₂ : ∀ (x : Projectivization (ZMod p) (Fin 3 → ZMod p)), x ∈ B → x.submodule ≤ U := by
                  intro x hx
                  have h₁₃ : x.submodule ≤ U ∨ x.submodule ≤ V := h₈ x hx
                  cases h₁₃ with
                  | inl h₁₃ => exact h₁₃
                  | inr h₁₃ =>
                    exfalso
                    have h₁₄ : ∃ (x : Projectivization (ZMod p) (Fin 3 → ZMod p)), x ∈ B ∧ x.submodule ≤ V := ⟨x, hx, h₁₃⟩
                    exact h₁₀ h₁₄
                have h₁₃ : ∃ (x : Projectivization (ZMod p) (Fin 3 → ZMod p)), x ∈ B := by
                  by_cases h₁₄ : B.Nonempty
                  · classical
                    obtain ⟨x, hx⟩ := h₁₄
                    exact ⟨x, hx⟩
                  · exfalso
                    have h₁₅ : B = ∅ := by
                      apply Set.eq_empty_of_forall_not_mem
                      intro x hx
                      exact h₁₄ hx
                    rw [h₁₅] at hUV
                    have h₁₆ : ∃ (x : Projectivization (ZMod p) (Fin 3 → ZMod p)), x ∈ B ∧ ¬ x.submodule ≤ U ∧ ¬ x.submodule ≤ V := by
                      exfalso
                      have h₁₇ : ∀ (x : Projectivization (ZMod p) (Fin 3 → ZMod p)), x ∈ B → False := by
                        intro x hx
                        rw [h₁₅] at hx
                        exact hx
                      have h₁₈ : ∃ (x : Projectivization (ZMod p) (Fin 3 → ZMod p)), x ∈ B := by
                        classical
                        by_cases h₁₉ : B.Nonempty
                        · obtain ⟨x, hx⟩ := h₁₉
                          exact ⟨x, hx⟩
                        · exfalso
                          have h₂₀ : B = ∅ := by
                            apply Set.eq_empty_of_forall_not_mem
                            intro x hx
                            exact h₁₉ hx
                          rw [h₂₀] at hUV
                          simp_all
                      obtain ⟨x, hx⟩ := h₁₈
                      exact h₁₇ x hx
                    exact h₁₆
                obtain ⟨x, hx⟩ := h₁₃
                have h₁₄ : x.submodule ≤ U := h₁₂ x hx
                have h₁₅ : x.submodule ≤ V := h₁₁ x hx
                have h₁₆ : ∃ (x : Projectivization (ZMod p) (Fin 3 → ZMod p)), x ∈ B ∧ ¬ x.submodule ≤ U ∧ ¬ x.submodule ≤ V := by
                  exfalso
                  have h₁₇ : ¬ (x ∈ B ∧ ¬ x.submodule ≤ U ∧ ¬ x.submodule ≤ V) := h₇ x
                  have h₁₈ : x ∈ B := hx
                  have h₁₉ : ¬ (¬ x.submodule ≤ U ∧ ¬ x.submodule ≤ V) := by
                    intro h₂₀
                    exact h₁₇ ⟨h₁₈, h₂₀.1, h₂₀.2⟩
                  have h₂₀ : x.submodule ≤ U := h₁₄
                  have h₂₁ : x.submodule ≤ V := h₁₅
                  have h₂₂ : ¬ (¬ x.submodule ≤ U ∧ ¬ x.submodule ≤ V) := by
                    intro h₂₃
                    exact h₁₉ ⟨h₂₃.1, h₂₃.2⟩
                  simp_all
                exact h₁₆
            obtain ⟨x, hx⟩ := h₉
            obtain ⟨y, hy⟩ := h₁₀
            have h₁₁ : x ∈ B := hx
            have h₁₂ : y ∈ B := hy
            have h₁₃ : x.submodule ≤ U := by
              have h₁₄ : x.submodule ≤ U := by
                have h₁₅ : x.submodule ≤ U ∨ x.submodule ≤ V := h₈ x hx
                cases h₁₅ with
                | inl h₁₅ => exact h₁₅
                | inr h₁₅ =>
                  exfalso
                  have h₁₆ : ∃ (x : Projectivization (ZMod p) (Fin 3 → ZMod p)), x ∈ B ∧ x.submodule ≤ V := ⟨x, hx, h₁₅⟩
                  exact h₁₀ h₁₆
              exact h₁₄
            have h₁₄ : y.submodule ≤ V := by
              have h₁₅ : y.submodule ≤ U ∨ y.submodule ≤ V := h₈ y hy
              cases h₁₅ with
              | inl h₁₅ =>
                exfalso
                have h₁₆ : ∃ (x : Projectivization (ZMod p) (Fin 3 → ZMod p)), x ∈ B ∧ x.submodule ≤ U := ⟨y, hy, h₁₅⟩
                exact h₉ h₁₆
              | inr h₁₅ => exact h₁₅
            have h₁₅ : x ≠ y := by
              intro h₁₆
              have h₁₇ : x.submodule = y.submodule := by
                apply Projectivization.ext_iff.mpr
                simp_all [h₁₆]
                <;>
                (try aesop)
              have h₁₈ : x.submodule ≤ U := h₁₃
              have h₁₉ : y.submodule ≤ V := h₁₄
              have h₂₀ : x.submodule ≤ V := by
                calc
                  x.submodule = y.submodule := h₁₇
                  _ ≤ V := h₁₉
              have h₂₁ : ¬ x.submodule ≤ U ∧ ¬ x.submodule ≤ V := by
                have h₂₂ : ¬ (x ∈ B ∧ ¬ x.submodule ≤ U ∧ ¬ x.submodule ≤ V) := h₇ x
                have h₂₃ : x ∈ B := h₁₁
                have h₂₄ : ¬ (¬ x.submodule ≤ U ∧ ¬ x.submodule ≤ V) := by
                  intro h₂₅
                  exact h₂₂ ⟨h₂₃, h₂₅.1, h₂₅.2⟩
                have h₂₅ : x.submodule ≤ U := h₁₃
                have h₂₆ : x.submodule ≤ V := h₂₀
                have h₂₇ : ¬ (¬ x.submodule ≤ U ∧ ¬ x.submodule ≤ V) := by
                  intro h₂₈
                  exact h₂₄ ⟨h₂₈.1, h₂₈.2⟩
                simp_all
              exact h₂₁.1 h₁₈
            have h₁₆ : ∃ (x : Projectivization (ZMod p) (Fin 3 → ZMod p)), x ∈ B ∧ ¬ x.submodule ≤ U ∧ ¬ x.submodule ≤ V := by
              exfalso
              have h₁₇ : ¬ (x ∈ B ∧ ¬ x.submodule ≤ U ∧ ¬ x.submodule ≤ V) := h₇ x
              have h₁₈ : x ∈ B := h₁₁
              have h₁₉ : ¬ (¬ x.submodule ≤ U ∧ ¬ x.submodule ≤ V) := by
                intro h₂₀
                exact h₁₇ ⟨h₁₈, h₂₀.1, h₂₀.2⟩
              have h₂₀ : x.submodule ≤ U := h₁₃
              have h₂₁ : x.submodule ≤ V := h₂₀
              have h₂₂ : ¬ (¬ x.submodule ≤ U ∧ ¬ x.submodule ≤ V) := by
                intro h₂₃
                exact h₁₉ ⟨h₂₃.1, h₂₃.2⟩
              simp_all
            exact h₁₆
          exact h₆
        exact h₅
      have h₅ : False := by
        have h₆ : ∃ (U V : Submodule (ZMod p) (Fin 3 → ZMod p)), Module.finrank (ZMod p) U = 2 → Module.finrank (ZMod p) V = 2 → ∃ (x : Projectivization (ZMod p) (Fin 3 → ZMod p)), x ∈ B ∧ ¬ x.submodule ≤ U ∧ ¬ x.submodule ≤ V := h₄
        obtain ⟨U V hU hV hUV⟩ := h₆
        have h₇ : ∃ (x : Projectivization (ZMod p) (Fin 3 → ZMod p)), x ∈ B ∧ ¬ x.submodule ≤ U ∧ ¬ x.submodule ≤ V := hUV hU hV
        obtain ⟨x hx hxU hxV⟩ := h₇
        have h₈ : ∃ (x : Projectivization (ZMod p) (Fin 3 → ZMod p)), x ∈ B ∧ x.submodule ≤ U := by
          by_cases h₉ : ∃ (x : Projectivization (ZMod p) (Fin 3 → ZMod p)), x ∈ B ∧ x.submodule ≤ U
          · exact h₉
          · exfalso
            have h₁₀ : ∀ (x : Projectivization (ZMod p) (Fin 3 → ZMod p)), x ∈ B → x.submodule ≤ V := by
              intro x hx
              have h₁₁ : x.submodule ≤ U ∨ x.submodule ≤ V := by
                by_cases h₁₂ : x.submodule ≤ U
                · exact Or.inl h₁₂
                · exfalso
                  have h₁₃ : ∃ (x : Projectivization (ZMod p) (Fin 3 → ZMod p)), x ∈ B ∧ x.submodule ≤ U := ⟨x, hx, h₁₂⟩
                  exact h₉ h₁₃
              cases h₁₁ with
              | inl h₁₁ => exact h₁₁
              | inr h₁₁ => exact h₁₁
            have h₁₁ : ∃ (x : Projectivization (ZMod p) (Fin 3 → ZMod p)), x ∈ B ∧ x.submodule ≤ V := by
              by_cases h₁₂ : ∃ (x : Projectivization (ZMod p) (Fin 3 → ZMod p)), x ∈ B ∧ x.submodule ≤ V
              · exact h₁₂
              · exfalso
                have h₁₃ : ∀ (x : Projectivization (ZMod p) (Fin 3 → ZMod p)), x ∈ B → x.submodule ≤ U := by
                  intro x hx
                  have h₁₄ : x.submodule ≤ U ∨ x.submodule ≤ V := by
                    by_cases h₁₅ : x.submodule ≤ U
                    · exact Or.inl h₁₅
                    · exfalso
                      have h₁₆ : ∃ (x : Projectivization (ZMod p) (Fin 3 → ZMod p)), x ∈ B ∧ x.submodule ≤ U := ⟨x, hx, h₁₅⟩
                      exact h₉ h₁₆
                  cases h₁₄ with
                  | inl h₁₄ => exact h₁₄
                  | inr h₁₄ =>
                    exfalso
                    have h₁₇ : ∃ (x : Projectivization (ZMod p) (Fin 3 → ZMod p)), x ∈ B ∧ x.submodule ≤ V := ⟨x, hx, h₁₄⟩
                    exact h₁₂ h₁₇
                have h₁₄ : ∃ (x : Projectivization (ZMod p) (Fin 3 → ZMod p)), x ∈ B := by
                  by_cases h₁₅ : B.Nonempty
                  · classical
                    obtain ⟨x, hx⟩ := h₁₅
                    exact ⟨x, hx⟩
                  · exfalso
                    have h₁₆ : B = ∅ := by
                      apply Set.eq_empty_of_forall_not_mem
                      intro x hx
                      exact h₁₅ hx
                    rw [h₁₆] at hUV
                    have h₁₇ : ∃ (x : Projectivization (ZMod p) (Fin 3 → ZMod p)), x ∈ B ∧ ¬ x.submodule ≤ U ∧ ¬ x.submodule ≤ V := by
                      exfalso
                      have h₁₈ : ∀ (x : Projectivization (ZMod p) (Fin 3 → ZMod p)), x ∈ B → False := by
                        intro x hx
                        rw [h₁₆] at hx
                        exact hx
                      have h₁₉ : ∃ (x : Projectivization (ZMod p) (Fin 3 → ZMod p)), x ∈ B := by
                        classical
                        by_cases h₂₀ : B.Nonempty
                        · obtain ⟨x, hx⟩ := h₂₀
                          exact ⟨x, hx⟩
                        · exfalso
                          have h₂₁ : B = ∅ := by
                            apply Set.eq_empty_of_forall_not_mem
                            intro x hx
                            exact h₂₀ hx
                          rw [h₂₁] at hUV
                          simp_all
                      obtain ⟨x, hx⟩ := h₁₉
                      exact h₁₈ x hx
                    exact h₁₇
                obtain ⟨x, hx⟩ := h₁₄
                have h₁₅ : x.submodule ≤ U := h₁₃ x hx
                have h₁₆ : x.submodule ≤ V := h₁₁ x hx
                have h₁₇ : ∃ (x : Projectivization (ZMod p) (Fin 3 → ZMod p)), x ∈ B ∧ ¬ x.submodule ≤ U ∧ ¬ x.submodule ≤ V := by
                  exfalso
                  have h₁₈ : ¬ (x ∈ B ∧ ¬ x.submodule ≤ U ∧ ¬ x.submodule ≤ V) := h₇ x
                  have h₁₉ : x ∈ B := hx
                  have h₂₀ : ¬ (¬ x.submodule ≤ U ∧ ¬ x.submodule ≤ V) := by
                    intro h₂₁
                    exact h₁₈ ⟨h₁₉, h₂₁.1, h₂₁.2⟩
                  have h₂₁ : x.submodule ≤ U := h₁₅
                  have h₂₂ : x.submodule ≤ V := h₁₆
                  have h₂₃ : ¬ (¬ x.submodule ≤ U ∧ ¬ x.submodule ≤ V) := by
                    intro h₂₄
                    exact h₂₀ ⟨h₂₄.1, h₂₄.2⟩
                  simp_all
                exact h₁₇
            obtain ⟨x, hx⟩ := h₁₁
            have h₁₂ : x ∈ B := hx
            have h₁₃ : x.submodule ≤ V := by
              have h₁₄ : x.submodule ≤ U ∨ x.submodule ≤ V := by
                by_cases h₁₅ : x.submodule ≤ U
                · exact Or.inl h₁₅
                · exfalso
                  have h₁₆ : ∃ (x : Projectivization (ZMod p) (Fin 3 → ZMod p)), x ∈ B ∧ x.submodule ≤ U := ⟨x, hx, h₁₅⟩
                  exact h₉ h₁₆
              cases h₁₄ with
              | inl h₁₄ =>
                exfalso
                have h₁₅ : ∃ (x : Projectivization (ZMod p) (Fin 3 → ZMod p)), x ∈ B ∧ x.submodule ≤ U := ⟨x, hx, h₁₄⟩
                exact h₉ h₁₅
              | inr h₁₄ => exact h₁₄
            have h₁₄ : ¬ x.submodule ≤ V := hxV
            exact h₁₄ h₁₃
        obtain ⟨y hy hyU hyV⟩ := h₈
        have h₉ : y.submodule ≤ U := hyU
        have h₁₀ : ¬ y.submodule ≤ U := hxU
        exact h₁₀ h₉
  obtain ⟨W hw hB⟩ := h₁
  exact ⟨W, hw, fun x hx => hB x hx⟩
