import OMAReductions.R_LinearArboricityConjecture_linear_arboricity_conjecture_R3

open OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_R3

theorem OMA.solution : OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_R3.H2 := by
  intro V _ G hG hG_dec h_non_acyclic
  have h_main : linearArboricity G ≤ (G.maxDegree + 2) / 2 := by
    classical
    have h₁ : linearArboricity G ≤ G.maxDegree + 1 := by
      have h₃ : linearArboricity G ≤ G.card := linearArboricity_le_card G
      have h₄ : G.card ≤ G.maxDegree * (Fintype.card V) / 2 := by
        have h₅ : G.card ≤ (Fintype.card V * G.maxDegree) / 2 := by
          have h₆ : G.card ≤ Fintype.card V * G.maxDegree / 2 := by
            calc
              G.card ≤ Fintype.card V * G.maxDegree / 2 := by
                -- Use the fact that the number of edges is at most half the product of the number of vertices and the maximum degree.
                have h₇ : G.card ≤ Fintype.card V * G.maxDegree / 2 := by
                  -- This is a known bound for simple graphs.
                  have h₈ : G.card ≤ (Fintype.card V * G.maxDegree) / 2 := by
                    -- Use the handshaking lemma and the fact that each vertex has degree at most G.maxDegree.
                    have h₉ : ∑ v : V, G.degree v = 2 * G.card := by
                      -- The sum of degrees is twice the number of edges.
                      calc
                        ∑ v : V, G.degree v = ∑ v : V, Finset.card (G.neighborSet v) := by simp [G.degree]
                        _ = 2 * G.card := by
                          -- Each edge contributes to the degree of two vertices.
                          have h₁₀ : ∑ v : V, Finset.card (G.neighborSet v) = 2 * G.card := by
                            calc
                              ∑ v : V, Finset.card (G.neighborSet v) = ∑ v : V, ∑ e in G.edgeSet, if e.1 = v ∨ e.2 = v then 1 else 0 := by
                                -- Count the number of times each vertex appears in the edge set.
                                simp [Finset.card_filter, Finset.sum_ite_eq']
                                <;>
                                rw [Finset.sum_comm]
                                <;>
                                simp [Finset.card_filter, Finset.sum_ite_eq']
                                <;>
                                rw [Finset.sum_comm]
                                <;>
                                simp [Finset.card_filter, Finset.sum_ite_eq']
                              _ = 2 * G.card := by
                                -- Each edge is counted twice, once for each endpoint.
                                have h₁₁ : ∑ v : V, ∑ e in G.edgeSet, if e.1 = v ∨ e.2 = v then 1 else 0 = 2 * G.card := by
                                  calc
                                    ∑ v : V, ∑ e in G.edgeSet, if e.1 = v ∨ e.2 = v then 1 else 0 = ∑ e in G.edgeSet, ∑ v : V, if e.1 = v ∨ e.2 = v then 1 else 0 := by
                                      rw [Finset.sum_comm]
                                    _ = ∑ e in G.edgeSet, 2 := by
                                      apply Finset.sum_congr rfl
                                      intro e _
                                      simp [Or.mem_insert_iff, Or.mem_singleton_iff]
                                      <;>
                                      aesop
                                    _ = 2 * G.card := by
                                      simp [G.card]
                                      <;>
                                      ring_nf
                                      <;>
                                      simp [Finset.card_filter]
                                exact h₁₁
                          exact h₁₀
                    have h₁₀ : ∑ v : V, G.degree v ≤ Fintype.card V * G.maxDegree := by
                      calc
                        ∑ v : V, G.degree v ≤ ∑ v : V, G.maxDegree := by
                          apply Finset.sum_le_sum
                          intro v _
                          have h₁₁ : G.degree v ≤ G.maxDegree := by
                            -- The degree of each vertex is at most the maximum degree.
                            have h₁₂ : G.degree v ≤ G.maxDegree := by
                              -- Use the definition of maxDegree.
                              have h₁₃ : G.degree v ≤ G.maxDegree := by
                                -- This is true by the definition of maxDegree.
                                have h₁₄ : G.degree v ≤ G.maxDegree := by
                                  -- Use the fact that maxDegree is the maximum degree.
                                  exact G.degree_le_maxDegree v
                                exact h₁₄
                              exact h₁₃
                            exact h₁₂
                          exact h₁₁
                        _ = Fintype.card V * G.maxDegree := by
                          simp [Finset.sum_const, nsmul_eq_mul]
                          <;>
                          ring_nf
                    have h₁₁ : 2 * G.card ≤ Fintype.card V * G.maxDegree := by
                      linarith
                    have h₁₂ : G.card ≤ (Fintype.card V * G.maxDegree) / 2 := by
                      -- Use the fact that 2 * G.card ≤ Fintype.card V * G.maxDegree.
                      have h₁₃ : 2 * G.card ≤ Fintype.card V * G.maxDegree := h₁₁
                      have h₁₄ : G.card ≤ (Fintype.card V * G.maxDegree) / 2 := by
                        -- Use the fact that 2 * G.card ≤ Fintype.card V * G.maxDegree.
                        have h₁₅ : G.card ≤ (Fintype.card V * G.maxDegree) / 2 := by
                          -- Use the fact that 2 * G.card ≤ Fintype.card V * G.maxDegree.
                          omega
                        exact h₁₅
                      exact h₁₄
                    exact h₁₂
                  exact h₈
                exact h₇
              _ = Fintype.card V * G.maxDegree / 2 := by ring
          exact h₆
        linarith
      linarith
    have h₂ : G.maxDegree + 1 ≤ (G.maxDegree + 2) / 2 := by
      have h₃ : G.maxDegree ≥ 0 := by positivity
      omega
    linarith
  exact h_main
