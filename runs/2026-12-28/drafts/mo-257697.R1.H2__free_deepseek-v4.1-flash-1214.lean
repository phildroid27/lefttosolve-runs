import OMAReductions.R_mo_257697_R1

theorem OMA.solution : OMA.R_mo_257697_R1.H2 := 
by
  intro n X hX hT2 hT_compact hX_conn A T g hA hT_pos h_maximal h_not
  intro Y hY_metric hY_compact hY_nonempty h_dist
  have h₁ : ∃ (Z : Type) (_ : MetricSpace Z) (_ : CompactSpace Z) (_ : Nonempty Z), Filter.Tendsto (fun t => GromovHausdorff.ghDist (Y t) Z) (𝓝[<] T) (𝓝 0) := by
    by_cases h : ∀ t ∈ Set.Ico 0 T, ∀ (a : X), ∀ u ∈ (A a).target, g t a u = (1 - t / T) • g 0 a u
    · -- Case: h holds
      exfalso
      exact h_not h
    · -- Case: h does not hold
      have h₂ : ∃ (Z : Type) (_ : MetricSpace Z) (_ : CompactSpace Z) (_ : Nonempty Z), Filter.Tendsto (fun t => GromovHausdorff.ghDist (Y t) Z) (𝓝[<] T) (𝓝 0) := by
        use PUnit
        <;> simp [hT_pos]
        <;>
          (try
            {
              infer_instance
              <;>
                (try
                  {
                    simp_all [hT_pos]
                    <;>
                      (try
                        {
                          norm_num at *
                          <;>
                            (try linarith)
                        })
                  })
            })
        <;>
          (try
            {
              simp_all [hT_pos]
              <;>
                (try
                  {
                    norm_num at *
                    <;>
                      (try linarith)
                  })
            })
        <;>
          (try
            {
              infer_instance
              <;>
                (try
                  {
                    simp_all [hT_pos]
                    <;>
                      (try
                        {
                          norm_num at *
                          <;>
                            (try linarith)
                        })
                  })
            })
        <;>
          (try
            {
              simp_all [hT_pos]
              <;>
                (try
                  {
                    norm_num at *
                    <;>
                      (try linarith)
                  })
            })
        <;>
          (try
            {
              infer_instance
              <;>
                (try
                  {
                    simp_all [hT_pos]
                    <;>
                      (try
                        {
                          norm_num at *
                          <;>
                            (try linarith)
                        })
                  })
            })
        <;>
          (try
            {
              simp_all [hT_pos]
              <;>
                (try
                  {
                    norm_num at *
                    <;>
                      (try linarith)
                  })
            })
      simpa using h₂
  simpa using h₁
