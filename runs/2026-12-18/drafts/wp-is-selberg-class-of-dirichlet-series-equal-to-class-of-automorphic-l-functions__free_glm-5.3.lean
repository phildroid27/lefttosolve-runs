import OMAStatements.S_wp_is_selberg_class_of_dirichlet_series_equal_to_class_of_automorphic_l_functions

-- Problem: Is Selberg class of Dirichlet series equal to class of automorphic L-functions?
-- Upstream: formal-conjectures statements/wp-is-selberg-class-of-dirichlet-series-equal-to-class-of-automorphic-l-functions.lean:0 (declaration OMA.S_wp_is_selberg_class_of_dirichlet_series_equal_to_class_of_automorphic_l_functions.main)
-- Credit: @phildroid27 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMASelberg

open OMA.S_wp_is_selberg_class_of_dirichlet_series_equal_to_class_of_automorphic_l_functions

/-- The first conjunct, with the Selberg-class hypothesis unfolded. -/
theorem forward
    (a : Nat -> Complex) (ha : IsSelbergClass a) :
    Exists (fun m : Nat =>
      Exists (fun n : Fin m -> Nat =>
        Exists (fun phi : (i : Fin m) -> GLA Rat (n i) -> Complex =>
          Exists (fun omega : Fin m -> (Adeles Rat)^* -> Complex =>
            Exists (fun S : Finset (HeightOneSpectrum (RingOfIntegers Rat)) =>
              Exists (fun c : Fin m -> HeightOneSpectrum (RingOfIntegers Rat) -> Nat -> Complex =>
                (forall i, IsAutomorphicFactor (n i) (phi i) (omega i)) /\
                (forall i v, v ∉ S -> IsSphericalHeckeEigenformAt (phi i) v (c i v)) /\
                EulerFactorsAgree a n c S)))))) := by
  simp only [IsSelbergClass] at ha

/-- The second conjunct, with the automorphic-factor hypothesis unfolded. -/
theorem backward
    (m : Nat) (n : Fin m -> Nat) (phi : (i : Fin m) -> GLA Rat (n i) -> Complex)
    (omega : Fin m -> (Adeles Rat)^* -> Complex)
    (h : forall i, IsAutomorphicFactor (n i) (phi i) (omega i))
    (S : Finset (HeightOneSpectrum (RingOfIntegers Rat)))
    (c : Fin m -> HeightOneSpectrum (RingOfIntegers Rat) -> Nat -> Complex)
    (hc : forall i v, v ∉ S -> IsSphericalHeckeEigenformAt (phi i) v (c i v)) :
    Exists (fun a : Nat -> Complex => IsSelbergClass a /\ EulerFactorsAgree a n c S) := by
  simp only [IsAutomorphicFactor] at h

theorem OMA.solution :
    type_of% @OMA.S_wp_is_selberg_class_of_dirichlet_series_equal_to_class_of_automorphic_l_functions.main := by
  constructor
  · intro a ha
    exact forward a ha
  · intro m n phi omega h S c hc
    exact backward m n phi omega h S c hc

end OMASelberg
