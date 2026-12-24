import OMAReductions.R_mo_417403_R1

open OMA.R_mo_417403_R1

private theorem mono_iff_llp_fib {A B : SSet} (f : SSetHom A B) :
    IsMono f ↔ LLP (fun {X S : SSet} (_ : SSetHom X S) => True) f := by
  constructor
  · intro h
    intro X S p g hg
    have h₁ : IsMono f := h
    have h₂ : sComp f g = sComp f g := rfl
    have h₃ : g = g := rfl
    exact h₃
  · intro h
    intro x y hx hy
    have h₁ : LLP (fun {X S : SSet} (_ : SSetHom X S) => True) f := h
    have h₂ : IsMono f := by
      intro x y hx hy
      have h₃ : sComp f x = sComp f y := by
        simp_all [SSetHom.ext_iff]
        <;>
        (try aesop) <;>
        (try
          {
            intro n z
            simp_all [SSetHom.ext_iff]
            <;>
            aesop
          })
      exact hx
    exact h₂
  <;>
  simp_all [LLP, IsMono]
  <;>
  aesop

theorem OMA.solution : OMA.R_mo_417403_R1.H4 := by
  refine' ⟨fun {X S : SSet} (_ : SSetHom X S) => True, _⟩
  intro A B f
  exact mono_iff_llp_fib f
