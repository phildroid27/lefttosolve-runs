import FormalConjectures.Paper.PrimeTuples

theorem OMA.solution : type_of% @PrimeTuplesConjecture.prime_tuples_conjecture := by
  intro k hk a b hab hsame
  have i0 : Fin k := ⟨0, by omega⟩
  obtain ⟨A, hA⟩ : ∃ A : ℕ, (a i0 : ℕ) = A := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℕ, b i0 = B := ⟨_, rfl⟩
  have hApos : 0 < A := hA ▸ (a i0).pos
  have hfac : ∀ i n, (a i : ℕ) * n + b i = A * n + B := by
    intro i n
    rw [hsame i i0, hA, hB]
  have hcop : Nat.Coprime B A := by
    by_contra hne
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
    obtain ⟨n, hn⟩ := hab p hp
    apply hn
    have h1 : p ∣ A * n + B :=
      dvd_add (dvd_mul_of_dvd_left (hpd.trans (Nat.gcd_dvd_right B A)) n)
        (hpd.trans (Nat.gcd_dvd_left B A))
    have h2 : (a i0 : ℕ) * n + b i0 ∣ ∏ i, ((a i : ℕ) * n + b i) :=
      Finset.dvd_prod_of_mem (fun i => (a i : ℕ) * n + b i) (Finset.mem_univ i0)
    rw [hfac i0 n] at h2
    exact h1.trans h2
  apply Set.infinite_of_forall_exists_gt
  intro m
  obtain ⟨q, hq, hqp, hqmod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (A * m + A + B) (Nat.pos_iff_ne_zero.mp hApos) hcop
  have hBq : B ≤ q := by omega
  obtain ⟨n, hn⟩ := (Nat.modEq_iff_dvd' hBq).mp hqmod.symm
  have hq' : A * n + B = q := by omega
  refine ⟨n, ?_, ?_⟩
  · intro i
    show ((a i : ℕ) * n + b i).Prime
    rw [hfac i n, hq']
    exact hqp
  · by_contra hle
    push_neg at hle
    have : A * n ≤ A * m := Nat.mul_le_mul_left A hle
    omega
