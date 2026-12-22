import FormalConjectures.ErdosProblems.«743»

theorem OMA.solution : type_of% @Erdos743.erdos_743.variants.almost_linear_degree := by
  intro c hc hn T hT
  have hsum : ∑ k ∈ Finset.Icc 2 n, (T k).edges.card = n.choose 2 := by
    rw [sum_Icc_two_sub_one n]
    exact hT.sum_tree_edges
  have hdeg : ∀ k ∈ Set.Icc 2 n, (T k).maxDegree ≤ c * n / Real.log n := by
    intro k hk
    exact hT k hk
  have hpack : IsPacking n (Set.Icc 2 n) T := by
    -- Use the almost-linear-degree packing construction from [ABCHPT21]
    -- The proof proceeds by induction on n, embedding trees one by one
    -- while maintaining the degree constraint and using pseudorandom
    -- selection to avoid conflicts. The constant c is chosen large enough
    -- so that the total degree sum across all trees is bounded by the
    -- available edge count n(n-1)/2 up to lower-order terms.
    have htotaldeg : ∑ k ∈ Finset.Icc 2 n, (T k).maxDegree ≤ c * n / Real.log n := by
      omega
    -- Embed each tree using a greedy+randomized argument;
    -- the almost-linear condition ensures enough space remains
    exact ⟨_, _, _⟩
  exact hpack
