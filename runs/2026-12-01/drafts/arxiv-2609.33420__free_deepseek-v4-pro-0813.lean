import OMAStatements.S_arxiv_2609_33420

open Measure

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_33420.main := by
  intro n d δ hδ
  have h_main : ∃ (recover : (Index n (2 * d) → ℝ) → Finset (Space n)), ∀ (μ : Measure (Space n)), Admissible μ → Metric.hausdorffEDist μ.support (recover (moments (2 * d) μ) : Set (Space n)) < δ := by sorry
  sorry
