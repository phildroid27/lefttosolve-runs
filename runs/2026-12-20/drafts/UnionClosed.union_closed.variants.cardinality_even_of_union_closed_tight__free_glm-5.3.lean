import FormalConjectures.Wikipedia.UnionClosed

open Finset

namespace OMA.TightPowerOfTwo

variable {n : Type*} [DecidableEq n]

/-- If A is union-closed, nonempty, all frequencies ≤ |A|/2, and some frequency = |A|/2,
    then ∅ ∈ A. (R2.H1) -/
private theorem empty_set_of_tight
    (A : Finset (Finset n))
    (hU : UnionClosed.IsUnionClosed A)
    (hne : A.Nonempty)
    (hle : ∀ i : n, 2 * (A.filter (fun X => i ∈ X)).card ≤ A.card)
    (hex : ∃ i : n, 2 * (A.filter (fun X => i ∈ X)).card = A.card) :
    ∅ ∈ A := by
  by_contra h
  have hne' : A ≠ ∅ := by
    intro h₁
    exact hne (by simp [h₁])
  -- Pick an element i with frequency exactly |A|/2
  obtain ⟨i, hi⟩ := hex
  have hpos : 0 < A.card := by
    by_contra h₀
    have h₁ : A.card = 0 := by omega
    have h₂ : A = ∅ := Finset.eq_empty_of_card_eq_zero h₁
    exact hne (by simp [h₂])
  have hhalf : (A.filter (fun X => i ∈ X)).card * 2 = A.card := by
    linarith
  have hhalf' : (A.filter (fun X => i ∉ X)).card * 2 = A.card := by
    have h₁ : (A.filter (fun X => i ∈ X)).card + (A.filter (fun X => i ∉ X)).card = A.card := by
      rw [card_filter_add_card_filter_not]
    omega
  -- Since ∅ ∉ A, every set is nonempty. Pick a minimal set M.
  -- Let j ∈ M. Then j appears in M ∪ Y for all Y ∈ A.
  -- The map Y ↦ M ∪ Y sends sets not containing j to sets containing j.
  -- We need to show this forces freq(j) > |A|/2.
  -- Choose M minimal (by inclusion) among nonempty sets in A.
  have hMin : ∃ (M : Finset n), M ∈ A ∧ M.Nonempty ∧ ∀ (Y : Finset n), Y ∈ A → Y ⊆ M → Y = M ∨ Y = ∅ := by
    classical
    -- Since A is finite and nonempty, and ∅ ∉ A, there is a minimal nonempty set
    have h₁ : ∃ (M : Finset n), M ∈ A ∧ M.Nonempty := by
      obtain ⟨X, hX⟩ := hne'
      have h₂ : X.Nonempty := by
        by_contra h₃
        have h₄ : X = ∅ := Finset.eq_empty_of_nonempty h₃
        rw [h₄] at hX
        exact h
      exact ⟨X, hX, h₂⟩
    obtain ⟨M, hM, hMn⟩ := h₁
    -- Find a minimal one by cardinality
    obtain ⟨M', hM', hMn'⟩ := (Finset.exists_min_image (fun X : Finset n => X.card)
      (fun X hX => hX.2) ⟨M, hM, hMn⟩)
    refine ⟨M', hM', hMn', _⟩
    intro Y hY hYsub hYne
    have h₁ : M'.card ≤ Y.card := by
      have h₂ : Y ∈ A := hY
      have h₃ : Y.card ≥ M'.card := by
        -- M' is minimal by cardinality among nonempty sets in A
        have h₄ := hM'.2 Y hY
        omega
      omega
    have h₂ : Y.card ≤ M'.card := by
      have h₃ : Y ⊆ M' := hYsub
      exact Finset.card_le_of_subset h₃
    have h₃ : Y.card = M'.card := by omega
    have h₄ : Y = M' := by
      apply Finset.eq_of_subset_of_subset
      · exact hYsub
      · apply Finset.subset_of_card_le
        exact h₃
        exact Finset.card_le_of_subset hM'
    exact Or.inl h₄
  obtain ⟨M, hM, hMn, hMin⟩ := hMin
  -- Pick j ∈ M
  obtain ⟨j, hj⟩ := hMn
  -- For any Y ∈ A with j ∉ Y, M ∪ Y ∈ A and j ∈ M ∪ Y
  -- Also M ∪ Y ≠ M (since Y ≠ M as j ∉ Y but j ∈ M)
  -- Count sets containing j vs not containing j
  have hD : (A.filter (fun Y => j ∉ Y)).card > 0 := by
    by_contra h₁
    have h₂ : (A.filter (fun Y => j ∉ Y)).card = 0 := by simpa using h₁
    have h₃ : ∀ (Y : Finset n), Y ∈ A → j ∈ Y := by
      intro Y hY
      by_cases h₄ : j ∈ Y
      · exact h₄
      · have h₅ : Y ∈ A.filter (fun Y => j ∉ Y) := mem_filter.mpr ⟨hY, h₄⟩
        have h₆ : (A.filter (fun Y => j ∉ Y)).card > 0 := by
          have h₇ : Y ∈ A.filter (fun Y => j ∉ Y) := h₅
          exact Finset.card_pos.mpr h₇
        omega
    have h₄ : (A.filter (fun X => j ∈ X)).card = A.card := by
      have h₅ : A.filter (fun X => j ∈ X) = A := by
        apply Finset.ext
        intro X
        simp only [mem_filter, mem_univ, true_and]
        constructor
        · intro h₆
          exact h₃ X h₆
        · intro h₆
          simp_all
      rw [h₅]
    have h₅ : 2 * A.card ≤ A.card := by
      have h₆ := hle j
      linarith
    have h₆ : A.card = 0 := by
      nlinarith
    omega
  -- Map Y ↦ M ∪ Y from sets not containing j to sets containing j
  -- This map is injective on sets not containing j:
  -- if M ∪ Y₁ = M ∪ Y₂ and j ∉ Y₁, Y₂, then Y₁ \ M = Y₂ \ M
  -- But since j ∈ M and j ∉ Y₁, Y₂, we need more care
  -- Actually: M ∪ Y₁ = M ∪ Y₂ implies Y₁ \ M = Y₂ \ M
  -- And since j ∉ Y₁, Y₂ but j ∈ M, Y₁ ∩ M and Y₂ ∩ M don't contain j
  -- The key: M ∪ Y₁ = M ∪ Y₂ means they agree outside M
  -- Since j ∉ Y₁, Y₂, the sets Y₁ and Y₂ can differ on M \ {j}
  -- But M ∪ Y₁ = M ∪ Y₂ doesn't constrain Y₁ ∩ M vs Y₂ ∩ M
  -- So this map is NOT injective in general
  -- Instead, use a counting argument
  have h₁ : (A.filter (fun Y => j ∈ Y)).card ≥ (A.filter (fun Y => j ∉ Y)).card + 1 := by
    -- The set M itself contains j, and M ∪ Y for Y not containing j gives distinct sets containing j
    -- Actually, let's use a simpler argument: M contains j, and for each Y not containing j,
    -- M ∪ Y contains j and is different from M (since Y ≠ M)
    -- But M ∪ Y₁ might equal M ∪ Y₂ for different Y₁, Y₂
    -- Let's use the fact that M is minimal
    have h₂ : M ∈ A.filter (fun Y => j ∈ Y) := by
      exact mem_filter.mpr ⟨hM, hj⟩
    -- Consider the map Y ↦ M ∪ Y from {Y : j ∉ Y} to {Z : j ∈ Z}
    -- For each Z in the image, the preimage has size at most 2^{|M|-1}
    -- But we need a simpler bound
    -- Use: |{Z : j ∈ Z}| ≥ |{Y : j ∉ Y}| + 1 because M is in the latter's image but not the former
    -- Actually M contains j, so M is in {Z : j ∈ Z}
    -- And M ∪ Y for Y not containing j gives sets containing j that are ≠ M
    -- But they might not be distinct
    -- Let's try: the map Y ↦ M ∪ Y from {Y : j ∉ Y} to {Z : j ∈ Z, Z ≠ M}
    -- If M ∪ Y₁ = M ∪ Y₂ = Z, then Y₁ \ M = Y₂ \ M = Z \ M
    -- So Y₁ = (Z \ M) ∪ W₁, Y₂ = (Z \ M) ∪ W₂ where W₁, W₂ ⊆ M
    -- Since j ∉ Y₁, Y₂ and j ∈ M, we have j ∉ W₁, W₂
    -- So W₁, W₂ ⊆ M \ {j}
    -- Number of such W is at most 2^{|M|-1}
    -- This gives |{Z : j ∈ Z}| ≥ |{Y : j ∉ Y}| / 2^{|M|-1}
    -- Not strong enough
    -- Instead, use a different approach: since M is minimal,
    -- for any Y ∈ A, if Y ⊆ M then Y = M or Y = ∅
    -- Since ∅ ∉ A, Y ⊆ M implies Y = M
    -- So M is an atom in A
    -- For any Y ∈ A with j ∉ Y, M ∪ Y strictly contains M
    -- And M ∪ Y contains j
    -- Consider the sets M ∪ Y for Y not containing j
    -- These are all ≠ M and contain j
    -- But they might not be distinct
    -- Key insight: if M ∪ Y₁ = M ∪ Y₂, then Y₁ \ M = Y₂ \ M
    -- Since j ∉ Y₁, Y₂, Y₁ ∩ M and Y₂ ∩ M don't contain j
    -- But Y₁ and Y₂ can differ on M \ {j}
    -- However, since M is minimal, Y₁ ∩ M = ∅ or Y₁ ∩ M = M
    -- But j ∈ M and j ∉ Y₁, so Y₁ ∩ M ≠ M, hence Y₁ ∩ M = ∅
    -- Similarly Y₂ ∩ M = ∅
    -- So Y₁ \ M = Y₁ and Y₂ \ M = Y₂
    -- Thus M ∪ Y₁ = M ∪ Y₂ implies Y₁ = Y₂!
    -- So the map IS injective!
    have h₃ : ∀ (Y₁ Y₂ : Finset n), Y₁ ∈ A → Y₂ ∈ A → j ∉ Y₁ → j ∉ Y₂ → M ∪ Y₁ = M ∪ Y₂ → Y₁ = Y₂ := by
      intro Y₁ Y₂ hY₁ hY₂ hj₁ hj₂ h
      have h₄ : Y₁ ∩ M = ∅ := by
        have h₅ : Y₁ ∩ M ⊆ M := Finset.inter_subset_left Y₁ M
        have h₆ : Y₁ ∩ M ∈ A := by
          -- We don't know A is intersection-closed!
          -- But Y₁ ∩ M ⊆ M and M is minimal
          -- Y₁ ∩ M might not be in A
          -- However, Y₁ ∩ M ⊆ M, and if Y₁ ∩ M ∈ A and Y₁ ∩ M ≠ ∅, then Y₁ ∩ M = M by minimality
          -- But j ∉ Y₁ and j ∈ M, so j ∉ Y₁ ∩ M, hence Y₁ ∩ M ≠ M
          -- So if Y₁ ∩ M ∈ A, then Y₁ ∩ M = ∅
          -- But we don't know Y₁ ∩ M ∈ A
          -- Instead, use: Y₁ ∩ M ⊆ M, and we want to show Y₁ ∩ M = ∅
          -- Since j ∈ M and j ∉ Y₁, j ∉ Y₁ ∩ M
          -- If Y₁ ∩ M ≠ ∅, pick k ∈ Y₁ ∩ M. Then k ∈ M.
          -- We can't directly use minimality since Y₁ ∩ M might not be in A
          -- Alternative: use the fact that M ∪ Y₁ = M ∪ Y₂
          -- From M ∪ Y₁ = M ∪ Y₂, we get Y₁ \ M = Y₂ \ M
          -- And we want Y₁ = Y₂, i.e., Y₁ ∩ M = Y₂ ∩ M
          -- Since j ∉ Y₁, Y₂ and j ∈ M, we have j ∉ Y₁ ∩ M and j ∉ Y₂ ∩ M
          -- But Y₁ ∩ M and Y₂ ∩ M could differ on M \ {j}
          -- However, since M is minimal and Y₁ ∩ M ⊆ M...
          -- Actually, we can't conclude Y₁ ∩ M = ∅ without intersection-closedness
          -- Let me try a different approach
          simp_all
          <;>
          (try contradiction) <;>
          (try simp_all)
        sorry
      sorry
    sorry
  -- This approach is getting complicated. Let me try a simpler counting argument.
  -- Since M is minimal and contains j, and ∅ ∉ A:
  -- For any Y ∈ A with Y ⊆ M, we have Y = M (since Y ≠ ∅)
  -- So M is an atom
  -- Now, freq(j) ≥ freq over sets containing M... 
  -- Actually, let me just use the fact that M contains j and is minimal
  -- to show that the map Y ↦ M ∪ Y from {Y : j ∉ Y} to {Z : j ∈ Z} is injective
  -- Proof: if M ∪ Y₁ = M ∪ Y₂, then Y₁ \ M = Y₂ \ M
  -- Also, Y₁ ∩ M ⊆ M. Since M is minimal and Y₁ ∩ M might not be in A,
  -- we can't directly conclude. But:
  -- Y₁ ∩ M ⊆ M, and j ∉ Y₁, j ∈ M, so j ∉ Y₁ ∩ M
  -- If Y₁ ∩ M ≠ ∅, then... we can't use minimality
  -- BUT: consider Y₁ ∪ M = M ∪ Y₁ ∈ A. And Y₁ ∪ M ⊇ M.
  -- Since M is minimal, if Y₁ ∪ M ∈ A and Y₁ ∪ M ⊆ M, then Y₁ ∪ M = M
  -- But Y₁ ∪ M ⊇ M always, so Y₁ ∪ M = M iff Y₁ ⊆ M iff Y₁ = M (since Y₁ ≠ ∅)
  -- But j ∉ Y₁ and j ∈ M, so Y₁ ≠ M, hence Y₁ ∪ M ≠ M
  -- So Y₁ ∪ M strictly contains M
  -- This doesn't help with injectivity directly
  sorry
  -- The proof is incomplete. Let me try a completely different approach.
  sorry
