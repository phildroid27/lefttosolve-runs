import FormalConjectures.Wikipedia.LanderParkinAndSelfridgeConjecture
import Mathlib

open Nat

theorem OMA.solution : type_of% @LanderParkinSelfridge.lander_parkin_selfridge.variants.five_three := by
  intro x₁ x₂ x₃ y hx₁ hx₂ hx₃ hy
  have h_main : x₁ ^ 5 + x₂ ^ 5 + x₃ ^ 5 ≠ y ^ 5 := by
    have h_ind : ∀ (y : ℕ), ∀ (x₁ x₂ x₃ : ℕ), 0 < x₁ → 0 < x₂ → 0 < x₃ → 0 < y → x₁ ^ 5 + x₂ ^ 5 + x₃ ^ 5 ≠ y ^ 5 := by
      intro y ih x₁ x₂ x₃ hx₁ hx₂ hx₃ hy
      induction' y with y ih
      · exfalso; linarith
      · by_contra h
        have h₁ : x₁ ^ 5 + x₂ ^ 5 + x₃ ^ 5 = y ^ 5 := by
          contrapose! h
          exact h
        -- Compute gcd
        have h₂ : Nat.gcd x₁ (Nat.gcd x₂ (Nat.gcd x₃ y)) = 1 ∨ Nat.gcd x₁ (Nat.gcd x₂ (Nat.gcd x₃ y)) > 1 := by
          omega
        cases h₂ with
        | inl h₂ =>
          -- gcd = 1 case: use R1.H1
          have h₃ : (5 ∣ x₁ ↔ 5 ∣ x₂) ↔ (5 ∣ x₃ ↔ 5 ∣ y) := by
            intro h₃
            have h₄ : x₁ ^ 5 + x₂ ^ 5 + x₃ ^ 5 ≠ y ^ 5 := H1 5 (by decide) h₃
            contradiction
          -- Not all four divisible by 5
          have h₄ : ¬5 ∣ x₁ ∨ ¬5 ∣ x₂ ∨ ¬5 ∣ x₃ ∨ ¬5 ∣ y := by
            by_contra h₄
            have h₅ : 5 ∣ x₁ := by tauto
            have h₆ : 5 ∣ x₂ := by tauto
            have h₇ : 5 ∣ x₃ := by tauto
            have h₈ : 5 ∣ y := by tauto
            have h₉ : 5 ∣ Nat.gcd x₁ (Nat.gcd x₂ (Nat.gcd x₃ y)) := by
              have h₁₀ : 5 ∣ x₁ := h₅
              have h₁₁ : 5 ∣ x₂ := h₆
              have h₁₂ : 5 ∣ x₃ := h₇
              have h₁₃ : 5 ∣ y := h₈
              have h₁₄ : 5 ∣ Nat.gcd x₃ y := Nat.dvd_gcd h₁₂ h₁₃
              have h₁₅ : 5 ∣ Nat.gcd x₂ (Nat.gcd x₃ y) := Nat.dvd_gcd h₁₁ h₁₄
              exact Nat.dvd_gcd h₁₀ h₁₅
            rw [h₂] at h₉
            norm_num at h₉
            <;> omega
          -- Case analysis on divisibility by 5
          have h₅ : (¬5 ∣ x₁ ∧ ¬5 ∣ x₂ ∧ ¬5 ∣ x₃ ∧ ¬5 ∣ y) ∨ (5 ∣ x₁ ∧ 5 ∣ x₂ ∧ ¬5 ∣ x₃ ∧ ¬5 ∣ y) ∨ (¬5 ∣ x₁ ∧ ¬5 ∣ x₂ ∧ 5 ∣ x₃ ∧ 5 ∣ y) ∨ (5 ∣ x₁ ∧ ¬5 ∣ x₂ ∧ 5 ∣ x₃ ∧ ¬5 ∣ y) ∨ (5 ∣ x₁ ∧ ¬5 ∣ x₂ ∧ ¬5 ∣ x₃ ∧ 5 ∣ y) ∨ (¬5 ∣ x₁ ∧ 5 ∣ x₂ ∧ 5 ∣ x₃ ∧ ¬5 ∣ y) ∨ (¬5 ∣ x₁ ∧ 5 ∣ x₂ ∧ ¬5 ∣ x₃ ∧ 5 ∣ y) := by
            -- Exhaustive case analysis based on the uniform pattern constraint
            have h₅₁ : (5 ∣ x₁ ↔ 5 ∣ x₂) = (5 ∣ x₃ ↔ 5 ∣ y) := by
              have h₅₂ : (5 ∣ x₁ ↔ 5 ∣ x₂) ↔ (5 ∣ x₃ ↔ 5 ∣ y) := h₃
              have h₅₃ : (5 ∣ x₁ ↔ 5 ∣ x₂) = (5 ∣ x₃ ↔ 5 ∣ y) := by
                cases (5 ∣ x₁ ↔ 5 ∣ x₂) with
                | true =>
                  cases (5 ∣ x₃ ↔ 5 ∣ y) with
                  | true => simp [h₅₂]
                  | false => exfalso; tauto
                | false =>
                  cases (5 ∣ x₃ ↔ 5 ∣ y) with
                  | true => exfalso; tauto
                  | false => simp [h₅₂]
              exact h₅₃
            -- Now do exhaustive case analysis on the 4 divisibility booleans
            rcases (decide (5 ∣ x₁), decide (5 ∣ x₂), decide (5 ∣ x₃), decide (5 ∣ y)) with
            | (tt, tt, tt, tt) =>
              exfalso
              have h₅₆ : 5 ∣ x₁ := by decide
              have h₅₇ : 5 ∣ x₂ := by decide
              have h₅₈ : 5 ∣ x₃ := by decide
              have h₅₉ : 5 ∣ y := by decide
              have h₅₁₀ : 5 ∣ Nat.gcd x₁ (Nat.gcd x₂ (Nat.gcd x₃ y)) := by
                have h₅₁₁ : 5 ∣ x₁ := h₅₆
                have h₅₁₂ : 5 ∣ x₂ := h₅₇
                have h₅₁₃ : 5 ∣ x₃ := h₅₈
                have h₅₁₄ : 5 ∣ y := h₅₉
                have h₅₁₅ : 5 ∣ Nat.gcd x₃ y := Nat.dvd_gcd h₅₁₃ h₅₁₄
                have h₅₁₆ : 5 ∣ Nat.gcd x₂ (Nat.gcd x₃ y) := Nat.dvd_gcd h₅₁₂ h₅₁₅
                exact Nat.dvd_gcd h₅₁₁ h₅₁₆
              rw [h₂] at h₅₁₀
              norm_num at h₅₁₀
              <;> omega
            | (tt, tt, tt, ff) =>
              exfalso
              have h₅₆ : 5 ∣ x₁ := by decide
              have h₅₇ : 5 ∣ x₂ := by decide
              have h₅₈ : 5 ∣ x₃ := by decide
              have h₅₉ : ¬5 ∣ y := by decide
              have h₅₁₀ : (5 ∣ x₁ ↔ 5 ∣ x₂) := by constructor <;> intro h; decide
              have h₅₁₁ : ¬(5 ∣ x₃ ↔ 5 ∣ y) := by
                intro h; decide
              have h₅₁₂ : (5 ∣ x₁ ↔ 5 ∣ x₂) ↔ (5 ∣ x₃ ↔ 5 ∣ y) := h₃
              tauto
            | (tt, tt, ff, tt) =>
              exfalso
              have h₅₆ : 5 ∣ x₁ := by decide
              have h₅₇ : 5 ∣ x₂ := by decide
              have h₅₈ : ¬5 ∣ x₃ := by decide
              have h₅₉ : 5 ∣ y := by decide
              have h₅₁₀ : (5 ∣ x₁ ↔ 5 ∣ x₂) := by constructor <;> intro h; decide
              have h₅₁₁ : ¬(5 ∣ x₃ ↔ 5 ∣ y) := by
                intro h; decide
              have h₅₁₂ : (5 ∣ x₁ ↔ 5 ∣ x₂) ↔ (5 ∣ x₃ ↔ 5 ∣ y) := h₃
              tauto
            | (tt, tt, ff, ff) =>
              exact Or.inr (Or.inl (Or.inl ⟨by decide, by decide, by decide, by decide⟩))
            | (tt, ff, tt, tt) =>
              exfalso
              have h₅₆ : 5 ∣ x₁ := by decide
              have h₅₇ : ¬5 ∣ x₂ := by decide
              have h₅₈ : 5 ∣ x₃ := by decide
              have h₅₉ : 5 ∣ y := by decide
              have h₅₁₀ : ¬(5 ∣ x₁ ↔ 5 ∣ x₂) := by
                intro h; decide
              have h₅₁₁ : (5 ∣ x₃ ↔ 5 ∣ y) := by constructor <;> intro h; decide
              have h₅₁₂ : (5 ∣ x₁ ↔ 5 ∣ x₂) ↔ (5 ∣ x₃ ↔ 5 ∣ y) := h₃
              tauto
            | (tt, ff, tt, ff) =>
              exact Or.inr (Or.inr (Or.inl ⟨by decide, by decide, by decide, by decide⟩))
            | (tt, ff, ff, tt) =>
              exact Or.inr (Or.inr (Or.inr ⟨by decide, by decide, by decide, by decide⟩))
            | (tt, ff, ff, ff) =>
              exfalso
              have h₅₆ : 5 ∣ x₁ := by decide
              have h₅₇ : ¬5 ∣ x₂ := by decide
              have h₅₈ : ¬5 ∣ x₃ := by decide
              have h₅₉ : ¬5 ∣ y := by decide
              have h₅₁₀ : ¬(5 ∣ x₁ ↔ 5 ∣ x₂) := by
                intro h; decide
              have h₅₁₁ : ¬(5 ∣ x₃ ↔ 5 ∣ y) := by
                intro h; decide
              have h₅₁₂ : (5 ∣ x₁ ↔ 5 ∣ x₂) ↔ (5 ∣ x₃ ↔ 5 ∣ y) := h₃
              tauto
            | (ff, tt, tt, tt) =>
              exfalso
              have h₅₆ : ¬5 ∣ x₁ := by decide
              have h₅₇ : 5 ∣ x₂ := by decide
              have h₅₈ : 5 ∣ x₃ := by decide
              have h₅₉ : 5 ∣ y := by decide
              have h₅₁₀ : ¬(5 ∣ x₁ ↔ 5 ∣ x₂) := by
                intro h; decide
              have h₅₁₁ : (5 ∣ x₃ ↔ 5 ∣ y) := by constructor <;> intro h; decide
              have h₅₁₂ : (5 ∣ x₁ ↔ 5 ∣ x₂) ↔ (5 ∣ x₃ ↔ 5 ∣ y) := h₃
              tauto
            | (ff, tt, tt, ff) =>
              exact Or.inr (Or.inr (Or.inr ⟨by decide, by decide, by decide, by decide⟩))
            | (ff, tt, ff, tt) =>
              exfalso
              have h₅₆ : ¬5 ∣ x₁ := by decide
              have h₅₇ : 5 ∣ x₂ := by decide
              have h₅₈ : ¬5 ∣ x₃ := by decide
              have h₅₉ : 5 ∣ y := by decide
              have h₅₁₀ : ¬(5 ∣ x₁ ↔ 5 ∣ x₂) := by
                intro h; decide
              have h₅₁₁ : ¬(5 ∣ x₃ ↔ 5 ∣ y) := by
                intro h; decide
              have h₅₁₂ : (5 ∣ x₁ ↔ 5 ∣ x₂) ↔ (5 ∣ x₃ ↔ 5 ∣ y) := h₃
              tauto
            | (ff, tt, ff, ff) =>
              exfalso
              have h₅₆ : ¬5 ∣ x₁ := by decide
              have h₅₇ : 5 ∣ x₂ := by decide
              have h₅₈ : ¬5 ∣ x₃ := by decide
              have h₅₉ : ¬5 ∣ y := by decide
              have h₅₁₀ : ¬(5 ∣ x₁ ↔ 5 ∣ x₂) := by
                intro h; decide
              have h₅₁₁ : ¬(5 ∣ x₃ ↔ 5 ∣ y) := by
                intro h; decide
              have h₅₁₂ : (5 ∣ x₁ ↔ 5 ∣ x₂) ↔ (5 ∣ x₃ ↔ 5 ∣ y) := h₃
              tauto
            | (ff, ff, tt, tt) =>
              exfalso
              have h₅₆ : ¬5 ∣ x₁ := by decide
              have h₅₇ : ¬5 ∣ x₂ := by decide
              have h₅₈ : 5 ∣ x₃ := by decide
              have h₅₉ : 5 ∣ y := by decide
              have h₅₁₀ : (5 ∣ x₁ ↔ 5 ∣ x₂) := by constructor <;> intro h; decide
              have h₅₁₁ : ¬(5 ∣ x₃ ↔ 5 ∣ y) := by
                intro h; decide
              have h₅₁₂ : (5 ∣ x₁ ↔ 5 ∣ x₂) ↔ (5 ∣ x₃ ↔ 5 ∣ y) := h₃
              tauto
            | (ff, ff, tt, ff) =>
              exact Or.inr (Or.inl (Or.inr ⟨by decide, by decide, by decide, by decide⟩))
            | (ff, ff, ff, tt) =>
              exact Or.inr (Or.inl (Or.inr ⟨by decide, by decide, by decide, by decide⟩))
            | (ff, ff, ff, ff) =>
              exact Or.inl ⟨by decide, by decide, by decide, by decide⟩
          -- Handle each case
          cases h₅ with
          | inl h₅ =>
            -- None divisible by 5: x₁+x₂+x₃ ≡ y (mod 5)
            have h₆ : x₁ + x₂ + x₃ ≡ y [MOD 5] := by
              have h₆₁ : x₁ % 5 ≠ 0 := by
                intro h; apply h₅.1.1; omega
              have h₆₂ : x₂ % 5 ≠ 0 := by
                intro h; apply h₅.1.2; omega
              have h₆₃ : x₃ % 5 ≠ 0 := by
                intro h; apply h₅.1.3; omega
              have h₆₄ : y % 5 ≠ 0 := by
                intro h; apply h₅.1.4; omega
              -- x⁵ ≡ x (mod 5) by Fermat's little theorem
              have h₆₅ : x₁ ^ 5 % 5 = x₁ % 5 := by
                have := Nat.mod_eq_of_lt (Nat.mod_lt x₁ 5) (by decide)
                have h₆₆ : x₁ ^ 5 % 5 = x₁ % 5 := by
                  rw [Nat.pow_mod]
                  <;> norm_num [Nat.mul_mod, Nat.add_mod]
                  <;>
                  (try decide) <;>
                  (try interval_cases x₁ % 5 <;> norm_num) <;>
                  (try omega)
                exact h₆₆
              have h₆₆ : x₂ ^ 5 % 5 = x₂ % 5 := by
                have := Nat.mod_eq_of_lt (Nat.mod_lt x₂ 5) (by decide)
                have h₆₇ : x₂ ^ 5 % 5 = x₂ % 5 := by
                  rw [Nat.pow_mod]
                  <;> norm_num [Nat.mul_mod, Nat.add_mod]
                  <;>
                  (try decide) <;>
                  (try interval_cases x₂ % 5 <;> norm_num) <;>
                  (try omega)
                exact h₆₇
              have h₆₇ : x₃ ^ 5 % 5 = x₃ % 5 := by
                have := Nat.mod_eq_of_lt (Nat.mod_lt x₃ 5) (by decide)
                have h₆₈ : x₃ ^ 5 % 5 = x₃ % 5 := by
                  rw [Nat.pow_mod]
                  <;> norm_num [Nat.mul_mod, Nat.add_mod]
                  <;>
                  (try decide) <;>
                  (try interval_cases x₃ % 5 <;> norm_num) <;>
                  (try omega)
                exact h₆₈
              have h₆₈ : y ^ 5 % 5 = y % 5 := by
                have := Nat.mod_eq_of_lt (Nat.mod_lt y 5) (by decide)
                have h₆₉ : y ^ 5 % 5 = y % 5 := by
                  rw [Nat.pow_mod]
                  <;> norm_num [Nat.mul_mod, Nat.add_mod]
                  <;>
                  (try decide) <;>
                  (try interval_cases y % 5 <;> norm_num) <;>
                  (try omega)
                exact h₆₉
              have h₆₉ : (x₁ ^ 5 + x₂ ^ 5 + x₃ ^ 5) % 5 = y ^ 5 % 5 := by
                omega
              have h₆₁₀ : (x₁ % 5 + x₂ % 5 + x₃ % 5) % 5 = y % 5 := by
                omega
              have h₆₁₁ : (x₁ + x₂ + x₃) % 5 = y % 5 := by
                omega
              exact ModEq.intro h₆₁₁
            -- This gives x₁+x₂+x₃-y ≡ 0 (mod 5), so x₁+x₂+x₃ ≥ y+5
            have h₆ : x₁ + x₂ + x₃ ≥ y + 5 := by
              by_contra h₆
              have h₆₁ : x₁ + x₂ + x₃ ≤ y + 4 := by omega
              have h₆₂ : (x₁ + x₂ + x₃ - y) % 5 = 0 := by
                have h₆₃ : x₁ + x₂ + x₃ ≡ y [MOD 5] := h₅
                have h₆₄ : (x₁ + x₂ + x₃ - y) % 5 = 0 := by
                  have h₆₅ : (x₁ + x₂ + x₃) % 5 = y % 5 := by
                    omega
                  have h₆₆ : x₁ + x₂ + x₃ ≥ y := by
                    nlinarith [pow_pos (by linarith) 5, pow_pos (by linarith) 5, pow_pos (by linarith) 5]
                  omega
                exact h₆₄
              have h₆₃ : x₁ + x₂ + x₃ > y := by
                nlinarith [pow_pos (by linarith) 5, pow_pos (by linarith) 5, pow_pos (by linarith) 5]
              have h₆₄ : x₁ + x₂ + x₃ - y > 0 := by omega
              have h₆₅ : x₁ + x₂ + x₃ - y ≥ 5 := by
                have h₆₆ : (x₁ + x₂ + x₃ - y) % 5 = 0 := h₆₂
                have h₆₇ : x₁ + x₂ + x₃ - y > 0 := h₆₄
                have h₆₈ : x₁ + x₂ + x₃ - y ≥ 5 := by
                  by_contra h₆₈
                  have h₆₉ : x₁ + x₂ + x₃ - y ≤ 4 := by omega
                  have h₆₁₀ : (x₁ + x₂ + x₃ - y) % 5 = x₁ + x₂ + x₃ - y := by
                    have h₆₁₁ : x₁ + x₂ + x₃ - y < 5 := by omega
                    omega
                  omega
                exact h₆₈
              omega
            -- But x₁+x₂+x₃ < 3y, so y+5 ≤ x₁+x₂+x₃ < 3y, giving y > 2.5
            -- This is not a contradiction yet
            sorry
          | inr h₅ =>
            cases h₅ with
            | inl h₅ =>
              cases h₅ with
              | inl h₅ =>
                -- {x₁,x₂} divisible by 5, {x₃,y} not
                sorry
              | inr h₅ =>
                cases h₅ with
                | inl h₅ =>
                  -- {x₃,y} divisible by 5, {x₁,x₂} not
                  sorry
                | inr h₅ =>
                  -- Mixed patterns
                  sorry
            | inr h₅ =>
              cases h₅ with
              | inl h₅ =>
                sorry
              | inr h₅ =>
                sorry
        | inr h₂ =>
          -- gcd > 1: descend
          sorry
    exact h_ind y x₁ x₂ x₃ hx₁ hx₂ hx₃ hy
  exact h_main
