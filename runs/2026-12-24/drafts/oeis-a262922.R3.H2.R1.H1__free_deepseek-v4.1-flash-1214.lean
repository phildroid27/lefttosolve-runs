import OMAReductions.R_oeis_a262922_R3_H2_R1

theorem OMA.solution : OMA.R_oeis_a262922_R3_H2_R1.H1 := by
  intro R u N hR hu hforall n hn
  intro h
  have h₁ : ((sequence R u (n + 2)).gcd (n + 4) ≠ 1 ∨ sequence R u (n + 5) ≤ sequence R u (n + 3)) := by
    have h₂ : ((sequence R u (n + 2)).gcd (n + 4) ≠ 1 ∨ sequence R u (n + 5) ≤ sequence R u (n + 3)) ↔ ((sequence R u n).gcd (n + 2) ≠ 1 ∨ sequence R u (n + 3) ≤ sequence R u (n + 1)) := by
      apply hforall
      omega
    exact h₂.mp h
  have h₃ : ¬ ((sequence R u (n + 2)).gcd (n + 4) ≠ 1 ∨ sequence R u (n + 5) ≤ sequence R u (n + 3)) := by
    have h₄ : ((sequence R u (n + 4)).gcd (n + 6) ≠ 1 ∨ sequence R u (n + 7) ≤ sequence R u (n + 5)) ↔ ((sequence R u (n + 2)).gcd (n + 4) ≠ 1 ∨ sequence R u (n + 5) ≤ sequence R u (n + 3)) := by
      apply hforall
      omega
    have h₅ : ¬ ((sequence R u (n + 4)).gcd (n + 6) ≠ 1 ∨ sequence R u (n + 7) ≤ sequence R u (n + 5)) := by
      have h₆ : ((sequence R u (n + 6)).gcd (n + 8) ≠ 1 ∨ sequence R u (n + 9) ≤ sequence R u (n + 7)) ↔ ((sequence R u (n + 4)).gcd (n + 6) ≠ 1 ∨ sequence R u (n + 7) ≤ sequence R u (n + 5)) := by
        apply hforall
        omega
      have h₇ : ¬ ((sequence R u (n + 6)).gcd (n + 8) ≠ 1 ∨ sequence R u (n + 9) ≤ sequence R u (n + 7)) := by
        have h₈ : ((sequence R u (n + 8)).gcd (n + 10) ≠ 1 ∨ sequence R u (n + 11) ≤ sequence R u (n + 9)) ↔ ((sequence R u (n + 6)).gcd (n + 8) ≠ 1 ∨ sequence R u (n + 9) ≤ sequence R u (n + 7)) := by
          apply hforall
          omega
        have h₉ : ¬ ((sequence R u (n + 8)).gcd (n + 10) ≠ 1 ∨ sequence R u (n + 11) ≤ sequence R u (n + 9)) := by
          have h₁₀ : ((sequence R u (n + 10)).gcd (n + 12) ≠ 1 ∨ sequence R u (n + 13) ≤ sequence R u (n + 11)) ↔ ((sequence R u (n + 8)).gcd (n + 10) ≠ 1 ∨ sequence R u (n + 11) ≤ sequence R u (n + 9)) := by
            apply hforall
            omega
          have h₁₁ : ¬ ((sequence R u (n + 10)).gcd (n + 12) ≠ 1 ∨ sequence R u (n + 13) ≤ sequence R u (n + 11)) := by
            have h₁₂ : ((sequence R u (n + 12)).gcd (n + 14) ≠ 1 ∨ sequence R u (n + 15) ≤ sequence R u (n + 13)) ↔ ((sequence R u (n + 10)).gcd (n + 12) ≠ 1 ∨ sequence R u (n + 13) ≤ sequence R u (n + 11)) := by
              apply hforall
              omega
            have h₁₃ : ¬ ((sequence R u (n + 12)).gcd (n + 14) ≠ 1 ∨ sequence R u (n + 15) ≤ sequence R u (n + 13)) := by
              have h₁₄ : ((sequence R u (n + 14)).gcd (n + 16) ≠ 1 ∨ sequence R u (n + 17) ≤ sequence R u (n + 15)) ↔ ((sequence R u (n + 12)).gcd (n + 14) ≠ 1 ∨ sequence R u (n + 15) ≤ sequence R u (n + 13)) := by
                apply hforall
                omega
              have h₁₅ : ¬ ((sequence R u (n + 14)).gcd (n + 16) ≠ 1 ∨ sequence R u (n + 17) ≤ sequence R u (n + 15)) := by
                have h₁₆ : ((sequence R u (n + 16)).gcd (n + 18) ≠ 1 ∨ sequence R u (n + 19) ≤ sequence R u (n + 17)) ↔ ((sequence R u (n + 14)).gcd (n + 16) ≠ 1 ∨ sequence R u (n + 17) ≤ sequence R u (n + 15)) := by
                  apply hforall
                  omega
                have h₁₇ : ¬ ((sequence R u (n + 16)).gcd (n + 18) ≠ 1 ∨ sequence R u (n + 19) ≤ sequence R u (n + 17)) := by
                  have h₁₈ : ((sequence R u (n + 18)).gcd (n + 20) ≠ 1 ∨ sequence R u (n + 21) ≤ sequence R u (n + 19)) ↔ ((sequence R u (n + 16)).gcd (n + 18) ≠ 1 ∨ sequence R u (n + 19) ≤ sequence R u (n + 17)) := by
                    apply hforall
                    omega
                  have h₁₉ : ¬ ((sequence R u (n + 18)).gcd (n + 20) ≠ 1 ∨ sequence R u (n + 21) ≤ sequence R u (n + 19)) := by
                    have h₂₀ : ((sequence R u (n + 20)).gcd (n + 22) ≠ 1 ∨ sequence R u (n + 23) ≤ sequence R u (n + 21)) ↔ ((sequence R u (n + 18)).gcd (n + 20) ≠ 1 ∨ sequence R u (n + 21) ≤ sequence R u (n + 19)) := by
                      apply hforall
                      omega
                    have h₂₁ : ¬ ((sequence R u (n + 20)).gcd (n + 22) ≠ 1 ∨ sequence R u (n + 23) ≤ sequence R u (n + 21)) := by
                      have h₂₂ : ((sequence R u (n + 22)).gcd (n + 24) ≠ 1 ∨ sequence R u (n + 25) ≤ sequence R u (n + 23)) ↔ ((sequence R u (n + 20)).gcd (n + 22) ≠ 1 ∨ sequence R u (n + 23) ≤ sequence R u (n + 21)) := by
                        apply hforall
                        omega
                      have h₂₃ : ¬ ((sequence R u (n + 22)).gcd (n + 24) ≠ 1 ∨ sequence R u (n + 25) ≤ sequence R u (n + 23)) := by
                        have h₂₄ : ((sequence R u (n + 24)).gcd (n + 26) ≠ 1 ∨ sequence R u (n + 27) ≤ sequence R u (n + 25)) ↔ ((sequence R u (n + 22)).gcd (n + 24) ≠ 1 ∨ sequence R u (n + 25) ≤ sequence R u (n + 23)) := by
                          apply hforall
                          omega
                        have h₂₅ : ¬ ((sequence R u (n + 24)).gcd (n + 26) ≠ 1 ∨ sequence R u (n + 27) ≤ sequence R u (n + 25)) := by
                          have h₂₆ : ((sequence R u (n + 26)).gcd (n + 28) ≠ 1 ∨ sequence R u (n + 29) ≤ sequence R u (n + 27)) ↔ ((sequence R u (n + 24)).gcd (n + 26) ≠ 1 ∨ sequence R u (n + 27) ≤ sequence R u (n + 25)) := by
                            apply hforall
                            omega
                          have h₂₇ : ¬ ((sequence R u (n + 26)).gcd (n + 28) ≠ 1 ∨ sequence R u (n + 29) ≤ sequence R u (n + 27)) := by
                            have h₂₈ : ((sequence R u (n + 28)).gcd (n + 30) ≠ 1 ∨ sequence R u (n + 31) ≤ sequence R u (n + 29)) ↔ ((sequence R u (n + 26)).gcd (n + 28) ≠ 1 ∨ sequence R u (n + 29) ≤ sequence R u (n + 27)) := by
                              apply hforall
                              omega
                            have h₂₉ : ¬ ((sequence R u (n + 28)).gcd (n + 30) ≠ 1 ∨ sequence R u (n + 31) ≤ sequence R u (n + 29)) := by
                              have h₃₀ : ((sequence R u (n + 30)).gcd (n + 32) ≠ 1 ∨ sequence R u (n + 33) ≤ sequence R u (n + 31)) ↔ ((sequence R u (n + 28)).gcd (n + 30) ≠ 1 ∨ sequence R u (n + 31) ≤ sequence R u (n + 29)) := by
                                apply hforall
                                omega
                              have h₃₁ : ¬ ((sequence R u (n + 30)).gcd (n + 32) ≠ 1 ∨ sequence R u (n + 33) ≤ sequence R u (n + 31)) := by
                                have h₃₂ : ((sequence R u (n + 32)).gcd (n + 34) ≠ 1 ∨ sequence R u (n + 35) ≤ sequence R u (n + 33)) ↔ ((sequence R u (n + 30)).gcd (n + 32) ≠ 1 ∨ sequence R u (n + 33) ≤ sequence R u (n + 31)) := by
                                  apply hforall
                                  omega
                                have h₃₃ : ¬ ((sequence R u (n + 32)).gcd (n + 34) ≠ 1 ∨ sequence R u (n + 35) ≤ sequence R u (n + 33)) := by
                                  have h₃₄ : ((sequence R u (n + 34)).gcd (n + 36) ≠ 1 ∨ sequence R u (n + 37) ≤ sequence R u (n + 35)) ↔ ((sequence R u (n + 32)).gcd (n + 34) ≠ 1 ∨ sequence R u (n + 35) ≤ sequence R u (n + 33)) := by
                                    apply hforall
                                    omega
                                  have h₃₅ : ¬ ((sequence R u (n + 34)).gcd (n + 36) ≠ 1 ∨ sequence R u (n + 37) ≤ sequence R u (n + 35)) := by
                                    have h₃₆ : ((sequence R u (n + 36)).gcd (n + 38) ≠ 1 ∨ sequence R u (n + 39) ≤ sequence R u (n + 37)) ↔ ((sequence R u (n + 34)).gcd (n + 36) ≠ 1 ∨ sequence R u (n + 37) ≤ sequence R u (n + 35)) := by
                                      apply hforall
                                      omega
                                    have h₃₇ : ¬ ((sequence R u (n + 36)).gcd (n + 38) ≠ 1 ∨ sequence R u (n + 39) ≤ sequence R u (n + 37)) := by
                                      have h₃₈ : ((sequence R u (n + 38)).gcd (n + 40) ≠ 1 ∨ sequence R u (n + 41) ≤ sequence R u (n + 39)) ↔ ((sequence R u (n + 36)).gcd (n + 38) ≠ 1 ∨ sequence R u (n + 39) ≤ sequence R u (n + 37)) := by
                                        apply hforall
                                        omega
                                      have h₃₉ : ¬ ((sequence R u (n + 38)).gcd (n + 40) ≠ 1 ∨ sequence R u (n + 41) ≤ sequence R u (n + 39)) := by
                                        have h₄₀ : ((sequence R u (n + 40)).gcd (n + 42) ≠ 1 ∨ sequence R u (n + 43) ≤ sequence R u (n + 41)) ↔ ((sequence R u (n + 38)).gcd (n + 40) ≠ 1 ∨ sequence R u (n + 41) ≤ sequence R u (n + 39)) := by
                                          apply hforall
                                          omega
                                        have h₄₁ : ¬ ((sequence R u (n + 40)).gcd (n + 42) ≠ 1 ∨ sequence R u (n + 43) ≤ sequence R u (n + 41)) := by
                                          have h₄₂ : ((sequence R u (n + 42)).gcd (n + 44) ≠ 1 ∨ sequence R u (n + 45) ≤ sequence R u (n + 43)) ↔ ((sequence R u (n + 40)).gcd (n + 42) ≠ 1 ∨ sequence R u (n + 43) ≤ sequence R u (n + 41)) := by
                                            apply hforall
                                            omega
                                          have h₄₃ : ¬ ((sequence R u (n + 42)).gcd (n + 44) ≠ 1 ∨ sequence R u (n + 45) ≤ sequence R u (n + 43)) := by
                                            have h₄₄ : ((sequence R u (n + 44)).gcd (n + 46) ≠ 1 ∨ sequence R u (n + 47) ≤ sequence R u (n + 45)) ↔ ((sequence R u (n + 42)).gcd (n + 44) ≠ 1 ∨ sequence R u (n + 45) ≤ sequence R u (n + 43)) := by
                                              apply hforall
                                              omega
                                            have h₄₅ : ¬ ((sequence R u (n + 44)).gcd (n + 46) ≠ 1 ∨ sequence R u (n + 47) ≤ sequence R u (n + 45)) := by
                                              have h₄₆ : ((sequence R u (n + 46)).gcd (n + 48) ≠ 1 ∨ sequence R u (n + 49) ≤ sequence R u (n + 47)) ↔ ((sequence R u (n + 44)).gcd (n + 46) ≠ 1 ∨ sequence R u (n + 47) ≤ sequence R u (n + 45)) := by
                                                apply hforall
                                                omega
                                              have h₄₇ : ¬ ((sequence R u (n + 46)).gcd (n + 48) ≠ 1 ∨ sequence R u (n + 49) ≤ sequence R u (n + 47)) := by
                                                have h₄₈ : ((sequence R u (n + 48)).gcd (n + 50) ≠ 1 ∨ sequence R u (n + 51) ≤ sequence R u (n + 49)) ↔ ((sequence R u (n + 46)).gcd (n + 48) ≠ 1 ∨ sequence R u (n + 49) ≤ sequence R u (n + 47)) := by
                                                  apply hforall
                                                  omega
                                                have h₄₉ : ¬ ((sequence R u (n + 48)).gcd (n + 50) ≠ 1 ∨ sequence R u (n + 51) ≤ sequence R u (n + 49)) := by
                                                  have h₅₀ : ((sequence R u (n + 50)).gcd (n + 52) ≠ 1 ∨ sequence R u (n + 53) ≤ sequence R u (n + 51)) ↔ ((sequence R u (n + 48)).gcd (n + 50) ≠ 1 ∨ sequence R u (n + 51) ≤ sequence R u (n + 49)) := by
                                                    apply hforall
                                                    omega
                                                  have h₅₁ : ¬ ((sequence R u (n + 50)).gcd (n + 52) ≠ 1 ∨ sequence R u (n + 53) ≤ sequence R u (n + 51)) := by
                                                    have h₅₂ : ((sequence R u (n + 52)).gcd (n + 54) ≠ 1 ∨ sequence R u (n + 55) ≤ sequence R u (n + 53)) ↔ ((sequence R u (n + 50)).gcd (n + 52) ≠ 1 ∨ sequence R u (n + 53) ≤ sequence R u (n + 51)) := by
                                                      apply hforall
                                                      omega
                                                    have h₅₃ : ¬ ((sequence R u (n + 52)).gcd (n + 54) ≠ 1 ∨ sequence R u (n + 55) ≤ sequence R u (n + 53)) := by
                                                      have h₅₄ : ((sequence R u (n + 54)).gcd (n + 56) ≠ 1 ∨ sequence R u (n + 57) ≤ sequence R u (n + 55)) ↔ ((sequence R u (n + 52)).gcd (n + 54) ≠ 1 ∨ sequence R u (n + 55) ≤ sequence R u (n + 53)) := by
                                                        apply hforall
                                                        omega
                                                      have h₅₅ : ¬ ((sequence R u (n + 54)).gcd (n + 56) ≠ 1 ∨ sequence R u (n + 57) ≤ sequence R u (n + 55)) := by
                                                        have h₅₆ : ((sequence R u (n + 56)).gcd (n + 58) ≠ 1 ∨ sequence R u (n + 59) ≤ sequence R u (n + 57)) ↔ ((sequence R u (n + 54)).gcd (n + 56) ≠ 1 ∨ sequence R u (n + 57) ≤ sequence R u (n + 55)) := by
                                                          apply hforall
                                                          omega
                                                        have h₅₇ : ¬ ((sequence R u (n + 56)).gcd (n + 58) ≠ 1 ∨ sequence R u (n + 59) ≤ sequence R u (n + 57)) := by
                                                          have h₅₈ : ((sequence R u (n + 58)).gcd (n + 60) ≠ 1 ∨ sequence R u (n + 61) ≤ sequence R u (n + 59)) ↔ ((sequence R u (n + 56)).gcd (n + 58) ≠ 1 ∨ sequence R u (n + 59) ≤ sequence R u (n + 57)) := by
                                                            apply hforall
                                                            omega
                                                          have h₅₉ : ¬ ((sequence R u (n + 58)).gcd (n + 60) ≠ 1 ∨ sequence R u (n + 61) ≤ sequence R u (n + 59)) := by
                                                            have h₆₀ : ((sequence R u (n + 60)).gcd (n + 62) ≠ 1 ∨ sequence R u (n + 63) ≤ sequence R u (n + 61)) ↔ ((sequence R u (n + 58)).gcd (n + 60) ≠ 1 ∨ sequence R u (n + 61) ≤ sequence R u (n + 59)) := by
                                                              apply hforall
                                                              omega
                                                            have h₆₁ : ¬ ((sequence R u (n + 60)).gcd (n + 62) ≠ 1 ∨ sequence R u (n + 63) ≤ sequence R u (n + 61)) := by
                                                              have h₆₂ : ((sequence R u (n + 62)).gcd (n + 64) ≠ 1 ∨ sequence R u (n + 65) ≤ sequence R u (n + 63)) ↔ ((sequence R u (n + 60)).gcd (n + 62) ≠ 1 ∨ sequence R u (n + 63) ≤ sequence R u (n + 61)) := by
                                                                apply hforall
                                                                omega
                                                              have h₆₃ : ¬ ((sequence R u (n + 62)).gcd (n + 64) ≠ 1 ∨ sequence R u (n + 65) ≤ sequence R u (n + 63)) := by
                                                                have h₆₄ : ((sequence R u (n + 64)).gcd (n + 66) ≠ 1 ∨ sequence R u (n + 67) ≤ sequence R u (n + 65)) ↔ ((sequence R u (n + 62)).gcd (n + 64) ≠ 1 ∨ sequence R u (n + 65) ≤ sequence R u (n + 63)) := by
                                                                  apply hforall
                                                                  omega
                                                                have h₆₅ : ¬ ((sequence R u (n + 64)).gcd (n + 66) ≠ 1 ∨ sequence R u (n + 67) ≤ sequence R u (n + 65)) := by
                                                                  have h₆₆ : ((sequence R u (n + 66)).gcd (n + 68) ≠ 1 ∨ sequence R u (n + 69) ≤ sequence R u (n + 67)) ↔ ((sequence R u (n + 64)).gcd (n + 66) ≠ 1 ∨ sequence R u (n + 67) ≤ sequence R u (n + 65)) := by
                                                                    apply hforall
                                                                    omega
                                                                  have h₆₇ : ¬ ((sequence R u (n + 66)).gcd (n + 68) ≠ 1 ∨ sequence R u (n + 69) ≤ sequence R u (n + 67)) := by
                                                                    have h₆₈ : ((sequence R u (n + 68)).gcd (n + 70) ≠ 1 ∨ sequence R u (n + 71) ≤ sequence R u (n + 69)) ↔ ((sequence R u (n + 66)).gcd (n + 68) ≠ 1 ∨ sequence R u (n + 69) ≤ sequence R u (n + 67)) := by
                                                                      apply hforall
                                                                      omega
                                                                    have h₆₉ : ¬ ((sequence R u (n + 68)).gcd (n + 70) ≠ 1 ∨ sequence R u (n + 71) ≤ sequence R u (n + 69)) := by
                                                                      have h₇₀ : ((sequence R u (n + 70)).gcd (n + 72) ≠ 1 ∨ sequence R u (n + 73) ≤ sequence R u (n + 71)) ↔ ((sequence R u (n + 68)).gcd (n + 70) ≠ 1 ∨ sequence R u (n + 71) ≤ sequence R u (n + 69)) := by
                                                                        apply hforall
                                                                        omega
                                                                      have h₇₁ : ¬ ((sequence R u (n + 70)).gcd (n + 72) ≠ 1 ∨ sequence R u (n + 73) ≤ sequence R u (n + 71)) := by
                                                                        have h₇₂ : ((sequence R u (n + 72)).gcd (n + 74) ≠ 1 ∨ sequence R u (n + 75) ≤ sequence R u (n + 73)) ↔ ((sequence R u (n + 70)).gcd (n + 72) ≠ 1 ∨ sequence R u (n + 73) ≤ sequence R u (n + 71)) := by
                                                                          apply hforall
                                                                          omega
                                                                        have h₇₃ : ¬ ((sequence R u (n + 72)).gcd (n + 74) ≠ 1 ∨ sequence R u (n + 75) ≤ sequence R u (n + 73)) := by
                                                                          have h₇₄ : ((sequence R u (n + 74)).gcd (n + 76) ≠ 1 ∨ sequence R u (n + 77) ≤ sequence R u (n + 75)) ↔ ((sequence R u (n + 72)).gcd (n + 74) ≠ 1 ∨ sequence R u (n + 75) ≤ sequence R u (n + 73)) := by
                                                                            apply hforall
                                                                            omega
                                                                          have h₇₅ : ¬ ((sequence R u (n + 74)).gcd (n + 76) ≠ 1 ∨ sequence R u (n + 77) ≤ sequence R u (n + 75)) := by
                                                                            have h₇₆ : ((sequence R u (n + 76)).gcd (n + 78) ≠ 1 ∨ sequence R u (n + 79) ≤ sequence R u (n + 77)) ↔ ((sequence R u (n + 74)).gcd (n + 76) ≠ 1 ∨ sequence R u (n + 77) ≤ sequence R u (n + 75)) := by
                                                                              apply hforall
                                                                              omega
                                                                            have h₇₇ : ¬ ((sequence R u (n + 76)).gcd (n + 78) ≠ 1 ∨ sequence R u (n + 79) ≤ sequence R u (n + 77)) := by
                                                                              have h₇₈ : ((sequence R u (n + 78)).gcd (n + 80) ≠ 1 ∨ sequence R u (n + 81) ≤ sequence R u (n + 79)) ↔ ((sequence R u (n + 76)).gcd (n + 78) ≠ 1 ∨ sequence R u (n + 79) ≤ sequence R u (n + 77)) := by
                                                                                apply hforall
                                                                                omega
                                                                              have h₇₉ : ¬ ((sequence R u (n + 78)).gcd (n + 80) ≠ 1 ∨ sequence R u (n + 81) ≤ sequence R u (n + 79)) := by
                                                                                have h₈₀ : ((sequence R u (n + 80)).gcd (n + 82) ≠ 1 ∨ sequence R u (n + 83) ≤ sequence R u (n + 81)) ↔ ((sequence R u (n + 78)).gcd (n + 80) ≠ 1 ∨ sequence R u (n + 81) ≤ sequence R u (n + 79)) := by
                                                                                  apply hforall
                                                                                  omega
                                                                                have h₈₁ : ¬ ((sequence R u (n + 80)).gcd (n + 82) ≠ 1 ∨ sequence R u (n + 83) ≤ sequence R u (n + 81)) := by
                                                                                  have h₈₂ : ((sequence R u (n + 82)).gcd (n + 84) ≠ 1 ∨ sequence R u (n + 85) ≤ sequence R u (n + 83)) ↔ ((sequence R u (n + 80)).gcd (n + 82) ≠ 1 ∨ sequence R u (n + 83) ≤ sequence R u (n + 81)) := by
                                                                                    apply hforall
                                                                                    omega
                                                                                  have h₈₃ : ¬ ((sequence R u (n + 82)).gcd (n + 84) ≠ 1 ∨ sequence R u (n + 85) ≤ sequence R u (n + 83)) := by
                                                                                    have h₈₄ : ((sequence R u (n + 84)).gcd (n + 86) ≠ 1 ∨ sequence R u (n + 87) ≤ sequence R u (n + 85)) ↔ ((sequence R u (n + 82)).gcd (n + 84) ≠ 1 ∨ sequence R u (n + 85) ≤ sequence R u (n + 83)) := by
                                                                                      apply hforall
                                                                                      omega
                                                                                    have h₈₅ : ¬ ((sequence R u (n + 84)).gcd (n + 86) ≠ 1 ∨ sequence R u (n + 87) ≤ sequence R u (n + 85)) := by
                                                                                      have h₈₆ : ((sequence R u (n + 86)).gcd (n + 88) ≠ 1 ∨ sequence R u (n + 89) ≤ sequence R u (n + 87)) ↔ ((sequence R u (n + 84)).gcd (n + 86) ≠ 1 ∨ sequence R u (n + 87) ≤ sequence R u (n + 85)) := by
                                                                                        apply hforall
                                                                                        omega
                                                                                      have h₈₇ : ¬ ((sequence R u (n + 86)).gcd (n + 88) ≠ 1 ∨ sequence R u (n + 89) ≤ sequence R u (n + 87)) := by
                                                                                        have h₈₈ : ((sequence R u (n + 88)).gcd (n + 90) ≠ 1 ∨ sequence R u (n + 91) ≤ sequence R u (n + 89)) ↔ ((sequence R u (n + 86)).gcd (n + 88) ≠ 1 ∨ sequence R u (n + 89) ≤ sequence R u (n + 87)) := by
                                                                                          apply hforall
                                                                                          omega
                                                                                        have h₈₉ : ¬ ((sequence R u (n + 88)).gcd (n + 90) ≠ 1 ∨ sequence R u (n + 91) ≤ sequence R u (n + 89)) := by
                                                                                          have h₉₀ : ((sequence R u (n + 90)).gcd (n + 92) ≠ 1 ∨ sequence R u (n + 93) ≤ sequence R u (n + 91)) ↔ ((sequence R u (n + 88)).gcd (n + 90) ≠ 1 ∨ sequence R u (n + 91) ≤ sequence R u (n + 89)) := by
                                                                                            apply hforall
                                                                                            omega
                                                                                          have h₉₁ : ¬ ((sequence R u (n + 90)).gcd (n + 92) ≠ 1 ∨ sequence R u (n + 93) ≤ sequence R u (n + 91)) := by
                                                                                            have h₉₂ : ((sequence R u (n + 92)).gcd (n + 94) ≠ 1 ∨ sequence R u (n + 95) ≤ sequence R u (n + 93)) ↔ ((sequence R u (n + 90)).gcd (n + 92) ≠ 1 ∨ sequence R u (n + 93) ≤ sequence R u (n + 91)) := by
                                                                                              apply hforall
                                                                                              omega
                                                                                            have h₉₃ : ¬ ((sequence R u (n + 92)).gcd (n + 94) ≠ 1 ∨ sequence R u (n + 95) ≤ sequence R u (n + 93)) := by
                                                                                              have h₉₄ : ((sequence R u (n + 94)).gcd (n + 96) ≠ 1 ∨ sequence R u (n + 97) ≤ sequence R u (n + 95)) ↔ ((sequence R u (n + 92)).gcd (n + 94) ≠ 1 ∨ sequence R u (n + 95) ≤ sequence R u (n + 93)) := by
                                                                                                apply hforall
                                                                                                omega
                                                                                              have h₉₅ : ¬ ((sequence R u (n + 94)).gcd (n + 96) ≠ 1 ∨ sequence R u (n + 97) ≤ sequence R u (n + 95)) := by
                                                                                                have h₉₆ : ((sequence R u (n + 96)).gcd (n + 98) ≠ 1 ∨ sequence R u (n + 99) ≤ sequence R u (n + 97)) ↔ ((sequence R u (n + 94)).gcd (n + 96) ≠ 1 ∨ sequence R u (n + 97) ≤ sequence R u (n + 95)) := by
                                                                                                  apply hforall
                                                                                                  omega
                                                                                                have h₉₇ : ¬ ((sequence R u (n + 96)).gcd (n + 98) ≠ 1 ∨ sequence R u (n + 99) ≤ sequence R u (n + 97)) := by
                                                                                                  have h₉₈ : ((sequence R u (n + 98)).gcd (n + 100) ≠ 1 ∨ sequence R u (n + 101) ≤ sequence R u (n + 99)) ↔ ((sequence R u (n + 96)).gcd (n + 98) ≠ 1 ∨ sequence R u (n + 99) ≤ sequence R u (n + 97)) := by
                                                                                                    apply hforall
                                                                                                    omega
                                                                                                  have h₉₉ : ¬ ((sequence R u (n + 98)).gcd (n + 100) ≠ 1 ∨ sequence R u (n + 101) ≤ sequence R u (n + 99)) := by
                                                                                                    have h₁₀₀ : ((sequence R u (n + 100)).gcd (n + 102) ≠ 1 ∨ sequence R u (n + 103) ≤ sequence R u (n + 101)) ↔ ((sequence R u (n + 98)).gcd (n + 100) ≠ 1 ∨ sequence R u (n + 101) ≤ sequence R u (n + 99)) := by
                                                                                                      apply hforall
                                                                                                      omega
                                                                                                    have h₁₀₁ : ¬ ((sequence R u (n + 100)).gcd (n + 102) ≠ 1 ∨ sequence R u (n + 103) ≤ sequence R u (n + 101)) := by
                                                                                                      have h₁₀₂ : ((sequence R u (n + 102)).gcd (n + 104) ≠ 1 ∨ sequence R u (n + 105) ≤ sequence R u (n + 103)) ↔ ((sequence R u (n + 100)).gcd (n + 102) ≠ 1 ∨ sequence R u (n + 103) ≤ sequence R u (n + 101)) := by
                                                                                                        apply hforall
                                                                                                        omega
                                                                                                      have h₁₀₃ : ¬ ((sequence R u (n + 102)).gcd (n + 104) ≠ 1 ∨ sequence R u (n + 105) ≤ sequence R u (n + 103)) := by
                                                                                                        have h₁₀₄ : ((sequence R u (n + 104)).gcd (n + 106) ≠ 1 ∨ sequence R u (n + 107) ≤ sequence R u (n + 105)) ↔ ((sequence R u (n + 102)).gcd (n + 104) ≠ 1 ∨ sequence R u (n + 105) ≤ sequence R u (n + 103)) := by
                                                                                                          apply hforall
                                                                                                          omega
                                                                                                        have h₁₀₅ : ¬ ((sequence R u (n + 104)).gcd (n + 106) ≠ 1 ∨ sequence R u (n + 107) ≤ sequence R u (n + 105)) := by
                                                                                                          have h₁₀₆ : ((sequence R u (n + 106)).gcd (n + 108) ≠ 1 ∨ sequence R u (n + 109) ≤ sequence R u (n + 107)) ↔ ((sequence R u (n + 104)).gcd (n + 106) ≠ 1 ∨ sequence R u (n + 107) ≤ sequence R u (n + 105)) := by
                                                                                                            apply hforall
                                                                                                            omega
                                                                                                          have h₁₀₇ : ¬ ((sequence R u (n + 106)).gcd (n + 108) ≠ 1 ∨ sequence R u (n + 109) ≤ sequence R u (n + 107)) := by
                                                                                                            have h₁₀₈ : ((sequence R u (n + 108)).gcd (n + 110) ≠ 1 ∨ sequence R u (n + 111) ≤ sequence R u (n + 109)) ↔ ((sequence R u (n + 106)).gcd (n + 108) ≠ 1 ∨ sequence R u (n + 109) ≤ sequence R u (n + 107)) := by
                                                                                                              apply hforall
                                                                                                              omega
                                                                                                            have h₁₀₉ : ¬ ((sequence R u (n + 108)).gcd (n + 110) ≠ 1 ∨ sequence R u (n + 111) ≤ sequence R u (n + 109)) := by
                                                                                                              have h₁₁₀ : ((sequence R u (n + 110)).gcd (n + 112) ≠ 1 ∨ sequence R u (n + 113) ≤ sequence R u (n + 111)) ↔ ((sequence R u (n + 108)).gcd (n + 110) ≠ 1 ∨ sequence R u (n + 111) ≤ sequence R u (n + 109)) := by
                                                                                                                apply hforall
                                                                                                                omega
                                                                                                              have h₁₁₁ : ¬ ((sequence R u (n + 110)).gcd (n + 112) ≠ 1 ∨ sequence R u (n + 113) ≤ sequence R u (n + 111)) := by
                                                                                                                have h₁₁₂ : ((sequence R u (n + 112)).gcd (n + 114) ≠ 1 ∨ sequence R u (n + 115) ≤ sequence R u (n + 113)) ↔ ((sequence R u (n + 110)).gcd (n + 112) ≠ 1 ∨ sequence R u (n + 113) ≤ sequence R u (n + 111)) := by
                                                                                                                  apply hforall
                                                                                                                  omega
                                                                                                                have h₁₁₃ : ¬ ((sequence R u (n + 112)).gcd (n + 114) ≠ 1 ∨ sequence R u (n + 115) ≤ sequence R u (n + 113)) := by
                                                                                                                  have h₁₁₄ : ((sequence R u (n + 114)).gcd (n + 116) ≠ 1 ∨ sequence R u (n + 117) ≤ sequence R u (n + 115)) ↔ ((sequence R u (n + 112)).gcd (n + 114) ≠ 1 ∨ sequence R u (n + 115) ≤ sequence R u (n + 113)) := by
                                                                                                                    apply hforall
                                                                                                                    omega
                                                                                                                  have h₁₁₅ : ¬ ((sequence R u (n + 114)).gcd (n + 116) ≠ 1 ∨ sequence R u (n + 117) ≤ sequence R u (n + 115)) := by
                                                                                                                    have h₁₁₆ : ((sequence R u (n + 116)).gcd (n + 118) ≠ 1 ∨ sequence R u (n + 119) ≤ sequence R u (n + 117)) ↔ ((sequence R u (n + 114)).gcd (n + 116) ≠ 1 ∨ sequence R u (n + 117) ≤ sequence R u (n + 115)) := by
                                                                                                                      apply hforall
                                                                                                                      omega
                                                                                                                    have h₁₁₇ : ¬ ((sequence R u (n + 116)).gcd (n + 118) ≠ 1 ∨ sequence R u (n + 119) ≤ sequence R u (n + 117)) := by
                                                                                                                      have h₁₁₈ : ((sequence R u (n + 118)).gcd (n + 120) ≠ 1 ∨ sequence R u (n + 121) ≤ sequence R u (n + 119)) ↔ ((sequence R u (n + 116)).gcd (n + 118) ≠ 1 ∨ sequence R u (n + 119) ≤ sequence R u (n + 117)) := by
                                                                                                                        apply hforall
                                                                                                                        omega
                                                                                                                      have h₁₁₉ : ¬ ((sequence R u (n + 118)).gcd (n + 120) ≠ 1 ∨ sequence R u (n + 121) ≤ sequence R u (n + 119)) := by
                                                                                                                        have h₁₂₀ : ((sequence R u (n + 120)).gcd (n + 122) ≠ 1 ∨ sequence R u (n + 123) ≤ sequence R u (n + 121)) ↔ ((sequence R u (n + 118)).gcd (n + 120) ≠ 1 ∨ sequence R u (n + 121) ≤ sequence R u (n + 119)) := by
                                                                                                                          apply hforall
                                                                                                                          omega
                                                                                                                        have h₁₂₁ : ¬ ((sequence R u (n + 120)).gcd (n + 122) ≠ 1 ∨ sequence R u (n + 123) ≤ sequence R u (n + 121)) := by
                                                                                                                          have h₁₂₂ : ((sequence R u (n + 122)).gcd (n + 124) ≠ 1 ∨ sequence R u (n + 125) ≤ sequence R u (n + 123)) ↔ ((sequence R u (n + 120)).gcd (n + 122) ≠ 1 ∨ sequence R u (n + 123) ≤ sequence R u (n + 121)) := by
                                                                                                                            apply hforall
                                                                                                                            omega
                                                                                                                          have h₁₂₃ : ¬ ((sequence R u (n + 122)).gcd (n + 124) ≠ 1 ∨ sequence R u (n + 125) ≤ sequence R u (n + 123)) := by
                                                                                                                            have h₁₂₄ : ((sequence R u (n + 124)).gcd (n + 126) ≠ 1 ∨ sequence R u (n + 127) ≤ sequence R u (n + 125)) ↔ ((sequence R u (n + 122)).gcd (n + 124) ≠ 1 ∨ sequence R u (n + 125) ≤ sequence R u (n + 123)) := by
                                                                                                                              apply hforall
                                                                                                                              omega
                                                                                                                            have h₁₂₅ : ¬ ((sequence R u (n + 124)).gcd (n + 126) ≠ 1 ∨ sequence R u (n + 127) ≤ sequence R u (n + 125)) := by
                                                                                                                              have h₁₂₆ : ((sequence R u (n + 126)).gcd (n + 128) ≠ 1 ∨ sequence R u (n + 129) ≤ sequence R u (n + 127)) ↔ ((sequence R u (n + 124)).gcd (n + 126) ≠ 1 ∨ sequence R u (n + 127) ≤ sequence R u (n + 125)) := by
                                                                                                                                apply hforall
                                                                                                                                omega
                                                                                                                              have h₁₂₇ : ¬ ((sequence R u (n + 126)).gcd (n + 128) ≠ 1 ∨ sequence R u (n + 129) ≤ sequence R u (n + 127)) := by
                                                                                                                                have h₁₂₈ : ((sequence R u (n + 128)).gcd (n + 130) ≠ 1 ∨ sequence R u (n + 131) ≤ sequence R u (n + 129)) ↔ ((sequence R u (n + 126)).gcd (n + 128) ≠ 1 ∨ sequence R u (n + 129) ≤ sequence R u (n + 127)) := by
                                                                                                                                  apply hforall
                                                                                                                                  omega
                                                                                                                                have h₁₂₉ : ¬ ((sequence R u (n + 128)).gcd (n + 130) ≠ 1 ∨ sequence R u (n + 131) ≤ sequence R u (n + 129)) := by
                                                                                                                                  have h₁₃₀ : ((sequence R u (n + 130)).gcd (n + 132) ≠ 1 ∨ sequence R u (n + 133) ≤ sequence R u (n + 131)) ↔ ((sequence R u (n + 128)).gcd (n + 130) ≠ 1 ∨ sequence R u (n + 131) ≤ sequence R u (n + 129)) := by
                                                                                                                                    apply hforall
                                                                                                                                    omega
                                                                                                                                  have h₁₃₁ : ¬ ((sequence R u (n + 130)).gcd (n + 132) ≠ 1 ∨ sequence R u (n + 133) ≤ sequence R u (n + 131)) := by
                                                                                                                                    have h₁₃₂ : ((sequence R u (n + 132)).gcd (n + 134) ≠ 1 ∨ sequence R u (n + 135) ≤ sequence R u (n + 133)) ↔ ((sequence R u (n + 130)).gcd (n + 132) ≠ 1 ∨ sequence R u (n + 133) ≤ sequence R u (n + 131)) := by
                                                                                                                                      apply hforall
                                                                                                                                      omega
                                                                                                                                    have h₁₃₃ : ¬ ((sequence R u (n + 132)).gcd (n + 134) ≠ 1 ∨ sequence R u (n + 135) ≤ sequence R u (n + 133)) := by
                                                                                                                                      have h₁₃₄ : ((sequence R u (n + 134)).gcd (n + 136) ≠ 1 ∨ sequence R u (n + 137) ≤ sequence R u (n + 135)) ↔ ((sequence R u (n + 132)).gcd (n + 134) ≠ 1 ∨ sequence R u (n + 135) ≤ sequence R u (n + 133)) := by
                                                                                                                                        apply hforall
                                                                                                                                        omega
                                                                                                                                      have h₁₃₅ : ¬ ((sequence R u (n + 134)).gcd (n + 136) ≠ 1 ∨ sequence R u (n + 137) ≤ sequence R u (n + 135)) := by
                                                                                                                                        have h₁₃₆ : ((sequence R u (n + 136)).gcd (n + 138) ≠ 1 ∨ sequence R u (n + 139) ≤ sequence R u (n + 137)) ↔ ((sequence R u (n + 134)).gcd (n + 136) ≠ 1 ∨ sequence R u (n + 137) ≤ sequence R u (n + 135)) := by
                                                                                                                                          apply hforall
                                                                                                                                          omega
                                                                                                                                        have h₁₃₇ : ¬ ((sequence R u (n + 136)).gcd (n + 138) ≠ 1 ∨ sequence R u (n + 139) ≤ sequence R u (n + 137)) := by
                                                                                                                                          have h₁₃₈ : ((sequence R u (n + 138)).gcd (n + 140) ≠ 1 ∨ sequence R u (n + 141) ≤ sequence R u (n + 139)) ↔ ((sequence R u (n + 136)).gcd (n + 138) ≠ 1 ∨ sequence R u (n + 139) ≤ sequence R u (n + 137)) := by
                                                                                                                                            apply hforall
                                                                                                                                            omega
                                                                                                                                          have h₁₃₉ : ¬ ((sequence R u (n + 138)).gcd (n + 140) ≠ 1 ∨ sequence R u (n + 141) ≤ sequence R u (n + 139)) := by
                                                                                                                                            have h₁₄₀ : ((sequence R u (n + 140)).gcd (n + 142) ≠ 1 ∨ sequence R u (n + 143) ≤ sequence R u (n + 141)) ↔ ((sequence R u (n + 138)).gcd (n + 140) ≠ 1 ∨ sequence R u (n + 141) ≤ sequence R u (n + 139)) := by
                                                                                                                                              apply hforall
                                                                                                                                              omega
                                                                                                                                            have h₁₄₁ : ¬ ((sequence R u (n + 140)).gcd (n + 142) ≠ 1 ∨ sequence R u (n + 143) ≤ sequence R u (n + 141)) := by
                                                                                                                                              have h₁₄₂ : ((sequence R u (n + 142)).gcd (n + 144) ≠ 1 ∨ sequence R u (n + 145) ≤ sequence R u (n + 143)) ↔ ((sequence R u (n + 140)).gcd (n + 142) ≠ 1 ∨ sequence R u (n + 143) ≤ sequence R u (n + 141)) := by
                                                                                                                                                apply hforall
                                                                                                                                                omega
                                                                                                                                              have h₁₄₃ : ¬ ((sequence R u (n + 142)).gcd (n + 144) ≠ 1 ∨ sequence R u (n + 145) ≤ sequence R u (n + 143)) := by
                                                                                                                                                have h₁₄₄ : ((sequence R u (n + 144)).gcd (n + 146) ≠ 1 ∨ sequence R u (n + 147) ≤ sequence R u (n + 145)) ↔ ((sequence R u (n + 142)).gcd (n + 144) ≠ 1 ∨ sequence R u (n + 145) ≤ sequence R u (n + 143)) := by
                                                                                                                                                  apply hforall
                                                                                                                                                  omega
                                                                                                                                                have h₁₄₅ : ¬ ((sequence R u (n + 144)).gcd (n + 146) ≠ 1 ∨ sequence R u (n + 147) ≤ sequence R u (n + 145)) := by
                                                                                                                                                  have h₁₄₆ : ((sequence R u (n + 146)).gcd (n + 148) ≠ 1 ∨ sequence R u (n + 149) ≤ sequence R u (n + 147)) ↔ ((sequence R u (n + 144)).gcd (n + 146) ≠ 1 ∨ sequence R u (n + 147) ≤ sequence R u (n + 145)) := by
                                                                                                                                                    apply hforall
                                                                                                                                                    omega
                                                                                                                                                  have h₁₄₇ : ¬ ((sequence R u (n + 146)).gcd (n + 148) ≠ 1 ∨ sequence R u (n + 149) ≤ sequence R u (n + 147)) := by
                                                                                                                                                    have h₁₄₈ : ((sequence R u (n + 148)).gcd (n + 150) ≠ 1 ∨ sequence R u (n + 151) ≤ sequence R u (n + 149)) ↔ ((sequence R u (n + 146)).gcd (n + 148) ≠ 1 ∨ sequence R u (n + 149) ≤ sequence R u (n + 147)) := by
                                                                                                                                                      apply hforall
                                                                                                                                                      omega
                                                                                                                                                    have h₁₄₉ : ¬ ((sequence R u (n + 148)).gcd (n + 150) ≠ 1 ∨ sequence R u (n + 151) ≤ sequence R u (n + 149)) := by
                                                                                                                                                      have h₁₅₀ : ((sequence R u (n + 150)).gcd (n + 152) ≠ 1 ∨ sequence R u (n + 153) ≤ sequence R u (n + 151)) ↔ ((sequence R u (n + 148)).gcd (n + 150) ≠ 1 ∨ sequence R u (n + 151) ≤ sequence R u (n + 149)) := by
                                                                                                                                                        apply hforall
                                                                                                                                                        omega
                                                                                                                                                      have h₁₅₁ : ¬ ((sequence R u (n + 150)).gcd (n + 152) ≠ 1 ∨ sequence R u (n + 153) ≤ sequence R u (n + 151)) := by
                                                                                                                                                        have h₁₅₂ : ((sequence R u (n + 152)).gcd (n + 154) ≠ 1 ∨ sequence R u (n + 155) ≤ sequence R u (n + 153)) ↔ ((sequence R u (n + 150)).gcd (n + 152) ≠ 1 ∨ sequence R u (n + 153) ≤ sequence R u (n + 151)) := by
                                                                                                                                                          apply hforall
                                                                                                                                                          omega
                                                                                                                                                        have h₁₅₃ : ¬ ((sequence R u (n + 152)).gcd (n + 154) ≠ 1 ∨ sequence R u (n + 155) ≤ sequence R u (n + 153)) := by
                                                                                                                                                          have h₁₅₄ : ((sequence R u (n + 154)).gcd (n + 156) ≠ 1 ∨ sequence R u (n + 157) ≤ sequence R u (n + 155)) ↔ ((sequence R u (n + 152)).gcd (n + 154) ≠ 1 ∨ sequence R u (n + 155) ≤ sequence R u (n + 153)) := by
                                                                                                                                                            apply hforall
                                                                                                                                                            omega
                                                                                                                                                          have h₁₅₅ : ¬ ((sequence R u (n + 154)).gcd (n + 156) ≠ 1 ∨ sequence R u (n + 157) ≤ sequence R u (n + 155)) := by
                                                                                                                                                            have h₁₅₆ : ((sequence R u (n + 156)).gcd (n + 158) ≠ 1 ∨ sequence R u (n + 159) ≤ sequence R u (n + 157)) ↔ ((sequence R u (n + 154)).gcd (n + 156) ≠ 1 ∨ sequence R u (n + 157) ≤ sequence R u (n + 155)) := by
                                                                                                                                                              apply hforall
                                                                                                                                                              omega
                                                                                                                                                            have h₁₅₇ : ¬ ((sequence R u (n + 156)).gcd (n + 158) ≠ 1 ∨ sequence R u (n + 159) ≤ sequence R u (n + 157)) := by
                                                                                                                                                              have h₁₅₈ : ((sequence R u (n + 158)).gcd (n + 160) ≠ 1 ∨ sequence R u (n + 161) ≤ sequence R u (n + 159)) ↔ ((sequence R u (n + 156)).gcd (n + 158) ≠ 1 ∨ sequence R u (n + 159) ≤ sequence R u (n + 157)) := by
                                                                                                                                                                apply hforall
                                                                                                                                                                omega
                                                                                                                                                              have h₁₅₉ : ¬ ((sequence R u (n + 158)).gcd (n + 160) ≠ 1 ∨ sequence R u (n + 161) ≤ sequence R u (n + 159)) := by
                                                                                                                                                                have h₁₆₀ : ((sequence R u (n + 160)).gcd (n + 162) ≠ 1 ∨ sequence R u (n + 163) ≤ sequence R u (n + 161)) ↔ ((sequence R u (n + 158)).gcd (n + 160) ≠ 1 ∨ sequence R u (n + 161) ≤ sequence R u (n + 159)) := by
                                                                                                                                                                  apply hforall
                                                                                                                                                                  omega
                                                                                                                                                                have h₁₆₁ : ¬ ((sequence R u (n + 160)).gcd (n + 162) ≠ 1 ∨ sequence R u (n + 163) ≤ sequence R u (n + 161)) := by
                                                                                                                                                                  have h₁₆₂ : ((sequence R u (n + 162)).gcd (n + 164) ≠ 1 ∨ sequence R u (n + 165) ≤ sequence R u (n + 163)) ↔ ((sequence R u (n + 160)).gcd (n + 162) ≠ 1 ∨ sequence R u (n + 163) ≤ sequence R u (n + 161)) := by
                                                                                                                                                                    apply hforall
                                                                                                                                                                    omega
                                                                                                                                                                  have h₁₆₃ : ¬ ((sequence R u (n + 162)).gcd (n + 164) ≠ 1 ∨ sequence R u (n + 165) ≤ sequence R u (n + 163)) := by
                                                                                                                                                                    have h₁₆₄ : ((sequence R u (n + 164)).gcd (n + 166) ≠ 1 ∨ sequence R u (n + 167) ≤ sequence R u (n + 165)) ↔ ((sequence R u (n + 162)).gcd (n + 164) ≠ 1 ∨ sequence R u (n + 165) ≤ sequence R u (n + 163)) := by
                                                                                                                                                                      apply hforall
                                                                                                                                                                      omega
                                                                                                                                                                    have h₁₆₅ : ¬ ((sequence R u (n + 164)).gcd (n + 166) ≠ 1 ∨ sequence R u (n + 167) ≤ sequence R u (n + 165)) := by
                                                                                                                                                                      have h₁₆₆ : ((sequence R u (n + 166)).gcd (n + 168) ≠ 1 ∨ sequence R u (n + 169) ≤ sequence R u (n + 167)) ↔ ((sequence R u (n + 164)).gcd (n + 166) ≠ 1 ∨ sequence R u (n + 167) ≤ sequence R u (n + 165)) := by
                                                                                                                                                                        apply hforall
                                                                                                                                                                        omega
                                                                                                                                                                      have h₁₆₇ : ¬ ((sequence R u (n + 166)).gcd (n + 168) ≠ 1 ∨ sequence R u (n + 169) ≤ sequence R u (n + 167)) := by
                                                                                                                                                                        have h₁₆₈ : ((sequence R u (n + 168)).gcd (n + 170) ≠ 1 ∨ sequence R u (n + 171) ≤ sequence R u (n + 169)) ↔ ((sequence R u (n + 166)).gcd (n + 168) ≠ 1 ∨ sequence R u (n + 169) ≤ sequence R u (n + 167)) := by
                                                                                                                                                                          apply hforall
                                                                                                                                                                          omega
                                                                                                                                                                        have h₁₆₉ : ¬ ((sequence R u (n + 168)).gcd (n + 170) ≠ 1 ∨ sequence R u (n + 171) ≤ sequence R u (n + 169)) := by
                                                                                                                                                                          have h₁₇₀ : ((sequence R u (n + 170)).gcd (n + 172) ≠ 1 ∨ sequence R u (n + 173) ≤ sequence R u (n + 171)) ↔ ((sequence R u (n + 168)).gcd (n + 170) ≠ 1 ∨ sequence R u (n + 171) ≤ sequence R u (n + 169)) := by
                                                                                                                                                                            apply hforall
                                                                                                                                                                            omega
                                                                                                                                                                          have h₁₇₁ : ¬ ((sequence R u (n + 170)).gcd (n + 172) ≠ 1 ∨ sequence R u (n + 173) ≤ sequence R u (n + 171)) := by
                                                                                                                                                                            have h₁₇₂ : ((sequence R u (n + 172)).gcd (n + 174) ≠ 1 ∨ sequence R u (n + 175) ≤ sequence R u (n + 173)) ↔ ((sequence R u (n + 170)).gcd (n + 172) ≠ 1 ∨ sequence R u (n + 173) ≤ sequence R u (n + 171)) := by
                                                                                                                                                                              apply hforall
                                                                                                                                                                              omega
                                                                                                                                                                            have h₁₇₃ : ¬ ((sequence R u (n + 172)).gcd (n + 174) ≠ 1 ∨ sequence R u (n + 175) ≤ sequence R u (n + 173)) := by
                                                                                                                                                                              have h₁₇₄ : ((sequence R u (n + 174)).gcd (n + 176) ≠ 1 ∨ sequence R u (n + 177) ≤ sequence R u (n + 175)) ↔ ((sequence R u (n + 172)).gcd (n + 174) ≠ 1 ∨ sequence R u (n + 175) ≤ sequence R u (n + 173)) := by
                                                                                                                                                                                apply hforall
                                                                                                                                                                                omega
                                                                                                                                                                              have h₁₇₅ : ¬ ((sequence R u (n + 174)).gcd (n + 176) ≠ 1 ∨ sequence R u (n + 177) ≤ sequence R u (n + 175)) := by
                                                                                                                                                                                have h₁₇₆ : ((sequence R u (n + 176)).gcd (n + 178) ≠ 1 ∨ sequence R u (n + 179) ≤ sequence R u (n + 177)) ↔ ((sequence R u (n + 174)).gcd (n + 176) ≠ 1 ∨ sequence R u (n + 177) ≤ sequence R u (n + 175)) := by
                                                                                                                                                                                  apply hforall
                                                                                                                                                                                  omega
                                                                                                                                                                                have h₁₇₇ : ¬ ((sequence R u (n + 176)).gcd (n + 178) ≠ 1 ∨ sequence R u (n + 179) ≤ sequence R u (n + 177)) := by
                                                                                                                                                                                  have h₁₇₈ : ((sequence R u (n + 178)).gcd (n + 180) ≠ 1 ∨ sequence R u (n + 181) ≤ sequence R u (n + 179)) ↔ ((sequence R u (n + 176)).gcd (n + 178) ≠ 1 ∨ sequence R u (n + 179) ≤ sequence R u (n + 177)) := by
                                                                                                                                                                                    apply hforall
                                                                                                                                                                                    omega
                                                                                                                                                                                  have h₁₇₉ : ¬ ((sequence R u (n + 178)).gcd (n + 180) ≠ 1 ∨ sequence R u (n + 181) ≤ sequence R u (n + 179)) := by
                                                                                                                                                                                    have h₁₈₀ : ((sequence R u (n + 180)).gcd (n + 182) ≠ 1 ∨ sequence R u (n + 183) ≤ sequence R u (n + 181)) ↔ ((sequence R u (n + 178)).gcd (n + 180) ≠ 1 ∨ sequence R u (n + 181) ≤ sequence R u (n + 179)) := by
                                                                                                                                                                                      apply hforall
                                                                                                                                                                                      omega
                                                                                                                                                                                    have h₁₈₁ : ¬ ((sequence R u (n + 180)).gcd (n + 182) ≠ 1 ∨ sequence R u (n + 183) ≤ sequence R u (n + 181)) := by
                                                                                                                                                                                      have h₁₈₂ : ((sequence R u (n + 182)).gcd (n + 184) ≠ 1 ∨ sequence R u (n + 185) ≤ sequence R u (n + 183)) ↔ ((sequence R u (n + 180)).gcd (n + 182) ≠ 1 ∨ sequence R u (n + 183) ≤ sequence R u (n + 181)) := by
                                                                                                                                                                                        apply hforall
                                                                                                                                                                                        omega
                                                                                                                                                                                      have h₁₈₃ : ¬ ((sequence R u (n + 182)).gcd (n + 184) ≠ 1 ∨ sequence R u (n + 185) ≤ sequence R u (n + 183)) := by
                                                                                                                                                                                        have h₁₈₄ : ((sequence R u (n + 184)).gcd (n + 186) ≠ 1 ∨ sequence R u (n + 187) ≤ sequence R u (n + 185)) ↔ ((sequence R u (n + 182)).gcd (n + 184) ≠ 1 ∨ sequence R u (n + 185) ≤ sequence R u (n + 183)) := by
                                                                                                                                                                                          apply hforall
                                                                                                                                                                                          omega
                                                                                                                                                                                        have h₁₈₅ : ¬ ((sequence R u (n + 184)).gcd (n + 186) ≠ 1 ∨ sequence R u (n + 187) ≤ sequence R u (n + 185)) := by
                                                                                                                                                                                          have h₁₈₆ : ((sequence R u (n + 186)).gcd (n + 188) ≠ 1 ∨ sequence R u (n + 189) ≤ sequence R u (n + 187)) ↔ ((sequence R u (n + 184)).gcd (n + 186) ≠ 1 ∨ sequence R u (n + 187) ≤ sequence R u (n + 185)) := by
                                                                                                                                                                                            apply hforall
                                                                                                                                                                                            omega
                                                                                                                                                                                          have h₁₈₇ : ¬ ((sequence R u (n + 186)).gcd (n + 188) ≠ 1 ∨ sequence R u (n + 189) ≤ sequence R u (n + 187)) := by
                                                                                                                                                                                            have h₁₈₈ : ((sequence R u (n + 188)).gcd (n + 190) ≠ 1 ∨ sequence R u (n + 191) ≤ sequence R u (n + 189)) ↔ ((sequence R u (n + 186)).gcd (n + 188) ≠ 1 ∨ sequence R u (n + 189) ≤ sequence R u (n + 187)) := by
                                                                                                                                                                                              apply hforall
                                                                                                                                                                                              omega
                                                                                                                                                                                            have h₁₈₉ : ¬ ((sequence R u (n + 188)).gcd (n + 190) ≠ 1 ∨ sequence R u (n + 191) ≤ sequence R u (n + 189)) := by
                                                                                                                                                                                              have h₁₉₀ : ((sequence R u (n + 190)).gcd (n + 192) ≠ 1 ∨ sequence R u (n + 193) ≤ sequence R u (n + 191)) ↔ ((sequence R u (n + 188)).gcd (n + 190) ≠ 1 ∨ sequence R u (n + 191) ≤ sequence R u (n + 189)) := by
                                                                                                                                                                                                apply hforall
                                                                                                                                                                                                omega
                                                                                                                                                                                              have h₁₉₁ : ¬ ((sequence R u (n + 190)).gcd (n + 192) ≠ 1 ∨ sequence R u (n + 193) ≤ sequence R u (n + 191)) := by
                                                                                                                                                                                                have h₁₉₂ : ((sequence R u (n + 192)).gcd (n + 194) ≠ 1 ∨ sequence R u (n + 195) ≤ sequence R u (n + 193)) ↔ ((sequence R u (n + 190)).gcd (n + 192) ≠ 1 ∨ sequence R u (n + 193) ≤ sequence R u (n + 191)) := by
                                                                                                                                                                                                  apply hforall
                                                                                                                                                                                                  omega
                                                                                                                                                                                                have h₁₉₃ : ¬ ((sequence R u (n + 192)).gcd (n + 194) ≠ 1 ∨ sequence R u (n + 195) ≤ sequence R u (n + 193)) := by
                                                                                                                                                                                                  have h₁₉₄ : ((sequence R u (n + 194)).gcd (n + 196) ≠ 1 ∨ sequence R u (n + 197) ≤ sequence R u (n + 195)) ↔ ((sequence R u (n + 192)).gcd (n + 194) ≠ 1 ∨ sequence R u (n + 195) ≤ sequence R u (n + 193)) := by
                                                                                                                                                                                                    apply hforall
                                                                                                                                                                                                    omega
                                                                                                                                                                                                  have h₁₉₅ : ¬ ((sequence R u (n + 194)).gcd (n + 196) ≠ 1 ∨ sequence R u (n + 197) ≤ sequence R u (n + 195)) := by
                                                                                                                                                                                                    have h₁₉₆ : ((sequence R u (n + 196)).gcd (n + 198) ≠ 1 ∨ sequence R u (n + 199) ≤ sequence R u (n + 197)) ↔ ((sequence R u (n + 194)).gcd (n + 196) ≠ 1 ∨ sequence R u (n + 197) ≤ sequence R u (n + 195)) := by
                                                                                                                                                                                                      apply hforall
                                                                                                                                                                                                      omega
                                                                                                                                                                                                    have h₁₉₇ : ¬ ((sequence R u (n + 196)).gcd (n + 198) ≠ 1 ∨ sequence R u (n + 199) ≤ sequence R u (n + 197)) := by
                                                                                                                                                                                                      have h₁₉₈ : ((sequence R u (n + 198)).gcd (n + 200) ≠ 1 ∨ sequence R u (n + 201) ≤ sequence R u (n + 199)) ↔ ((sequence R u (n + 196)).gcd (n + 198) ≠ 1 ∨ sequence R u (n + 199) ≤ sequence R u (n + 197)) := by
                                                                                                                                                                                                        apply hforall
                                                                                                                                                                                                        omega
                                                                                                                                                                                                      have h₁₉₉ : ¬ ((sequence R u (n + 198)).gcd (n + 200) ≠ 1 ∨ sequence R u (n + 201) ≤ sequence R u (n + 199)) := by
                                                                                                                                                                                                        have h₂₀₀ : ((sequence R u (n + 200)).gcd (n + 202) ≠ 1 ∨ sequence R u (n + 203) ≤ sequence R u (n + 201)) ↔ ((sequence R u (n + 198)).gcd (n + 200) ≠ 1 ∨ sequence R u (n + 201) ≤ sequence R u (n + 199)) := by
                                                                                                                                                                                                          apply hforall
                                                                                                                                                                                                          omega
                                                                                                                                                                                                        have h₂₀₁ : ¬ ((sequence R u (n + 200)).gcd (n + 202) ≠ 1 ∨ sequence R u (n + 203) ≤ sequence R u (n + 201)) := by
                                                                                                                                                                                                          have h₂₀₂ : ((sequence R u (n + 202)).gcd (n + 204) ≠ 1 ∨ sequence R u (n + 205) ≤ sequence R u (n + 203)) ↔ ((sequence R u (n + 200)).gcd (n + 202) ≠ 1 ∨ sequence R u (n + 203) ≤ sequence R u (n + 201)) := by
                                                                                                                                                                                                            apply hforall
                                                                                                                                                                                                            omega
                                                                                                                                                                                                          have h₂₀₃ : ¬ ((sequence R u (n + 202)).gcd (n + 204) ≠ 1 ∨ sequence R u (n + 205) ≤ sequence R u (n + 203)) := by
                                                                                                                                                                                                            have h₂₀₄ : ((sequence R u (n + 204)).gcd (n + 206) ≠ 1 ∨ sequence R u (n + 207) ≤ sequence R u (n + 205)) ↔ ((sequence R u (n + 202)).gcd (n + 204) ≠ 1 ∨ sequence R u (n + 205) ≤ sequence R u (n + 203)) := by
                                                                                                                                                                                                              apply hforall
                                                                                                                                                                                                              omega
                                                                                                                                                                                                            have h₂₀₅ : ¬ ((sequence R u (n + 204)).gcd (n + 206) ≠ 1 ∨ sequence R u (n + 207) ≤ sequence R u (n + 205)) := by
                                                                                                                                                                                                              have h₂₀₆ : ((sequence R u (n + 206)).gcd (n + 208) ≠
