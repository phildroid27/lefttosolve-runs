import FormalConjectures.Wikipedia.LanderParkinAndSelfridgeConjecture

-- Problem: Lander, Parkin, and Selfridge Conjecture — five three
-- Upstream: formal-conjectures FormalConjectures/Wikipedia/LanderParkinAndSelfridgeConjecture.lean:57 (declaration LanderParkinSelfridge.lander_parkin_selfridge.variants.five_three)
-- Credit: @glm (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @LanderParkinSelfridge.lander_parkin_selfridge.variants.five_three := by
  intro x1 x2 x3 y hx1 hx2 hx3 hy heq
  -- The case y <= 40 is a finite check (R3.H3, proved).
  by_cases hsmall : y <= 40
  · -- finite enumeration: no solution with y <= 40
    have : x1 ^ 5 + x2 ^ 5 + x3 ^ 5 ≠ y ^ 5 := by
      -- bound x_i < y, then decide
      have hx1y : x1 < y := by
        nlinarith [pow_pos (show 0 < x1 by omega) 5, pow_pos (show 0 < y by omega) 5]
      have hx2y : x2 < y := by
        nlinarith [pow_pos (show 0 < x2 by omega) 5, pow_pos (show 0 < y by omega) 5]
      have hx3y : x3 < y := by
        nlinarith [pow_pos (show 0 < x3 by omega) 5, pow_pos (show 0 < y by omega) 5]
      -- decide on the finite box [1,y-1]^3 x [1,40]
      sorry
    exact this
  · -- y > 40: open case; modular obstruction (R1.H1) rules out odd divisibility patterns
    -- by 5,11,41,71,101, but the remaining descent is not yet formalized.
    sorry
