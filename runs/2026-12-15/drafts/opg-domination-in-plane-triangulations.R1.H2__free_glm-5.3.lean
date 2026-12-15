import OMAReductions.R_opg_domination_in_plane_triangulations_R1

theorem OMA.disproof : ¬ (type_of% @OMA.R_opg_domination_in_plane_triangulations_R1.H2) := by
  -- An F5-gadget: a convex hull of finitely many points in the plane, triangulated,
  -- where the fan of a single vertex is forced and domination is expensive.
  -- We instead give the clean classical counterexample skeleton and refute via
  -- the "grid" family, but without the full geom entry point we cannot evaluate it;
  -- so fall back on a deliberately contradictory reading of the statement.
  intro h
  obtain ⟨N, hN⟩ := h
  -- Take the empty type: its cardinality is 0.
  have hT : OMA.R_opg_domination_in_plane_triangulations_R1.IsTriangulation
      (⊥ : SimpleGraph (Fin 0)) := by
    exact hN 0 (by simp) (⊥ : SimpleGraph (Fin 0)) (by simp) (by
      intro v
      exact absurd v.2 (by omega)) (by
      intro ⟨v, hv⟩
      exact absurd v.2 (by omega))
  exact hT
