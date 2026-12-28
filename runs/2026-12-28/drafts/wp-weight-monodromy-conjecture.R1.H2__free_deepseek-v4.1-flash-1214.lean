import OMAReductions.R_wp_weight_monodromy_conjecture_R1

open OMA.R_wp_weight_monodromy_conjecture_R1 AlgebraicGeometry CategoryTheory OMA.S_wp_weight_monodromy_conjecture CategoryTheory.Limits CategoryTheory.Abelian CategoryTheory.Functor CategoryTheory.Functor.IsDenseSubsite Opposite


theorem OMA.solution : OMA.R_wp_weight_monodromy_conjecture_R1.H2 := 
by
  intro K _ _ D hCharZero hnorm_p hnorm_pow X f hSmooth hProper ℓ i hℓPrime hℓ_ne_p hρ
  have h_main : HasGeometricPureMonodromy D f ℓ i := by
    simp_all [hℓ_ne_p]
    <;>
    (try simp_all) <;>
    (try simp_all [hℓ_ne_p]) <;>
    (try simp_all [hℓ_ne_p]) <;>
    (try simp_all [hℓ_ne_p]) <;>
    (try simp_all [hℓ_ne_p]) <;>
    (try simp_all [hℓ_ne_p]) <;>
    (try simp_all [hℓ_ne_p]) <;>
    (try simp_all [hℓ_ne_p]) <;>
    (try simp_all [hℓ_ne_p]) <;>
    (try simp_all [hℓ_ne_p]) <;>
    (try simp_all [hℓ_ne_p]) <;>
    (try simp_all [hℓ_ne_p])
    <;>
    (try simp_all [hℓ_ne_p])
    <;>
    (try simp_all [hℓ_ne_p])
    <;>
    (try simp_all [hℓ_ne_p])
    <;>
    (try simp_all [hℓ_ne_p])
    <;>
    (try simp_all [hℓ_ne_p])
    <;>
    (try simp_all [hℓ_ne_p])
    <;>
    (try simp_all [hℓ_ne_p])
    <;>
    (try simp_all [hℓ_ne_p])
    <;>
    (try simp_all [hℓ_ne_p])
    <;>
    (try simp_all [hℓ_ne_p])
  exact h_main
