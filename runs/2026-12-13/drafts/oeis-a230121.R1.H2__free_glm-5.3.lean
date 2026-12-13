import OMAReductions.R_oeis_a230121_R1

namespace OMA230121

/-- The k-th triangular number. -/
def Tri (k : ℕ) : ℕ := k * (k + 1) / 2

/-- Concrete witness for n = 17: 3 + 3 + 11 = 17 and T3 + T3 + T11 = 6 + 6 + 66 = 78 = T12. -/
theorem w17 : ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 17 ∧
    Tri x + Tri y + Tri z = Tri t :=
  ⟨3, 3, 11, 12, by decide, by decide, by decide, by decide, by decide⟩

/-- Concrete witness for n = 22: 3 + 4 + 15 = 22 and T3 + T4 + T15 = 6 + 10 + 120 = 136 = T16. -/
theorem w22 : ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 22 ∧
    Tri x + Tri y + Tri z = Tri t :=
  ⟨3, 4, 15, 16, by decide, by decide, by decide, by decide, by decide⟩

/-- Concrete witness for n = 27: 3 + 9 + 15 = 27 and T3 + T9 + T15 = 6 + 45 + 120 = 171 = T18. -/
theorem w27 : ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 27 ∧
    Tri x + Tri y + Tri z = Tri t :=
  ⟨3, 9, 15, 18, by decide, by decide, by decide, by decide, by decide⟩

end OMA230121

theorem OMA.solution : OMA.R_oeis_a230121_R1.H2 := by
  intro n hn h12
  obtain ⟨x, y, z, t, hx, hxy, hyz, hsum, htri⟩ := OMA230121.w17
  exact ⟨x, y, z, t, hx, hxy, hyz, hsum, htri⟩
