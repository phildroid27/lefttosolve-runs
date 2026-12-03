import OMAReductions.R_Arxiv_2107_12475_CollatzLike_R1_H2_R2

theorem OMA.solution : OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R2.H2 := by
  intro n hn hres hcond
  have h : n % 4374 ∈ ({0, 72, 126, 378, 648, 774, 864, 882, 1044, 1134, 1188, 1260, 1458, 1584, 1674, 1854, 1944, 2070, 2322, 2502, 2592, 2718, 2988, 3132, 3294, 3312, 3402, 3528, 3564, 3690, 3798, 4104} : Finset ℕ) := hres
  
  -- Case split on n % 4374
  have h₁ : n % 4374 = 0 ∨ n % 4374 = 72 ∨ ... := by
    rw [Finset.mem_insert_iff, ...] at h
    tauto
  
  -- For each case, prove 2 ∈ Nat.digits 3 (2 ^ n)
  cases h₁ with
  | inl h₁ => -- n % 4374 = 0
    -- Handle r = 0 case
    sorry
  | inr h₁ => -- n % 4374 = 72, etc.
    cases h₁ with
    | inl h₁ => -- n % 4374 = 72
      sorry
    | inr h₁ => -- ...
      sorry
