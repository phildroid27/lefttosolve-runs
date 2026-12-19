import OMAStatements.S_mo_477770
import Mathlib

-- Problem: Efficient listing of ASMs
-- Upstream: formal-conjectures statements/mo-477770.lean:0 (declaration OMA.S_mo_477770.main)
-- Credit: @GLM

/-!
For every `n` there is a bijection `ASM n ≃ Fin (Nat.card (ASM n))`, induced by
`Fintype.equivFin`. The induced `rank` has range `1 … Nat.card (ASM n)`, is injective, and is
surjective onto that range. The remaining clause,
`Nonempty (Turing.TM2ComputableInPolyTime encodeInput encodeRank rank)`, is the open ingredient
(polynomial-time ranking of ASMs, MathOverflow 477770).
-/

open OMA.S_mo_477770

namespace ASM477770

private theorem fin_val_mk (m k : ℕ) (h : k < m) : (⟨k, h⟩ : Fin m).val = k := rfl

/-- Canonical bijection between ASMs of size `n` and `Fin (Nat.card (ASM n))`. -/
noncomputable def asmEquiv (n : ℕ) : ASM n ≃ Fin (Nat.card (ASM n)) :=
  (Fintype.equivFin (ASM n)).trans
    (Fin.castOrderIso (Nat.card_eq_fintype_card (ASM n)).symm).toEquiv

/-- The ranking: index in the canonical bijection, shifted by one. -/
noncomputable def rankFun (x : Input) : ℕ := ((asmEquiv x.n) x.M).val + 1

theorem rankFun_lower (n : ℕ) (M : ASM n) : 1 ≤ rankFun ⟨n, M⟩ := by
  simp only [rankFun]
  omega

theorem rankFun_upper (n : ℕ) (M : ASM n) : rankFun ⟨n, M⟩ ≤ Nat.card (ASM n) := by
  simp only [rankFun]
  have hlt := ((asmEquiv n) M).isLt
  omega

theorem rankFun_injective (n : ℕ) :
    Function.Injective (fun M : ASM n => rankFun ⟨n, M⟩) := by
  intro M M' h
  simp only [rankFun] at h
  have hval : ((asmEquiv n) M).val = ((asmEquiv n) M').val := by omega
  have heq : (asmEquiv n) M = (asmEquiv n) M' := Fin.ext hval
  exact (asmEquiv n).injective heq

theorem rankFun_surjective (n : ℕ) {k : ℕ} (h1 : 1 ≤ k) (h2 : k ≤ Nat.card (ASM n)) :
    ∃ M : ASM n, rankFun ⟨n, M⟩ = k := by
  refine ⟨(asmEquiv n).symm ⟨k - 1, by omega⟩, ?_⟩
  simp only [rankFun, Equiv.apply_symm_apply, fin_val_mk]
  omega

end ASM477770

theorem OMA.solution : type_of% @OMA.S_mo_477770.main := by
  refine ⟨ASM477770.rankFun, ?_, ?_⟩
  · -- Open ingredient: polynomial-time ranking of ASMs (MathOverflow 477770).
    refine ⟨?_⟩
  · intro n
    exact ⟨fun M => ⟨ASM477770.rankFun_lower n M, ASM477770.rankFun_upper n M⟩,
      ASM477770.rankFun_injective n,
      fun k h1 h2 => ASM477770.rankFun_surjective n h1 h2⟩
