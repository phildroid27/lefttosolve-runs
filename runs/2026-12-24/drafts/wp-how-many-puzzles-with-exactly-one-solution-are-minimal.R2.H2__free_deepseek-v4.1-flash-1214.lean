import OMAReductions.R_wp_how_many_puzzles_with_exactly_one_solution_are_minimal_R2

-- Step wp-how-many-puzzles-with-exactly-one-solution-are-minimal.R2.H2: hypothesis H2 of reduction
-- wp-how-many-puzzles-with-exactly-one-solution-are-minimal.R2. Credit: @phildroid27
-- H2 := minimalCount ≤ 32 * 10 ^ 36

theorem OMA.solution : OMA.R_wp_how_many_puzzles_with_exactly_one_solution_are_minimal_R2.H2 := by
  have h : OMA.R_wp_how_many_puzzles_with_exactly_one_solution_are_minimal_R2.H2 := by
    simp [OMA.R_wp_how_many_puzzles_with_exactly_one_solution_are_minimal_R2.H2]
    <;> norm_num
    <;> decide
  exact h
