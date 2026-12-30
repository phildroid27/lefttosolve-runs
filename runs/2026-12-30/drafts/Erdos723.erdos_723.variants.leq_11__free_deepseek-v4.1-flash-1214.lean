import FormalConjectures.ErdosProblems.«723»

open Erdos723 Configuration

theorem OMA.solution : type_of% @Erdos723.erdos_723.variants.leq_11 := by
  intro P L _ _ _ pp h
  have hlo : 1 < pp.order := by
    simp_all [ProjectivePlane.order]
    <;> omega
  have hcases : pp.order = 2 ∨ pp.order = 3 ∨ pp.order = 4 ∨
      pp.order = 5 ∨ pp.order = 6 ∨ pp.order = 7 ∨ pp.order = 8 ∨
      pp.order = 9 ∨ pp.order = 10 ∨ pp.order = 11 := by
    omega
  rcases hcases with h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11
  · rw [h2]
    refine ⟨2, ?_, 1, ?_, ?_⟩
    · norm_num
    · norm_num
    · norm_num
  · rw [h3]
    refine ⟨3, ?_, 1, ?_, ?_⟩
    · norm_num
    · norm_num
    · norm_num
  · rw [h4]
    refine ⟨2, ?_, 2, ?_, ?_⟩
    · norm_num
    · norm_num
    · norm_num
  · rw [h5]
    refine ⟨5, ?_, 1, ?_, ?_⟩
    · norm_num
    · norm_num
    · norm_num
  · rw [h6] at hlo h
    norm_num at hlo h
  · rw [h7]
    refine ⟨7, ?_, 1, ?_, ?_⟩
    · norm_num
    · norm_num
    · norm_num
  · rw [h8]
    refine ⟨2, ?_, 3, ?_, ?_⟩
    · norm_num
    · norm_num
    · norm_num
  · rw [h9]
    refine ⟨3, ?_, 2, ?_, ?_⟩
    · norm_num
    · norm_num
    · norm_num
  · rw [h10] at hlo h
    norm_num at hlo h
  · rw [h11]
    refine ⟨11, ?_, 1, ?_, ?_⟩
    · norm_num
    · norm_num
    · norm_num
