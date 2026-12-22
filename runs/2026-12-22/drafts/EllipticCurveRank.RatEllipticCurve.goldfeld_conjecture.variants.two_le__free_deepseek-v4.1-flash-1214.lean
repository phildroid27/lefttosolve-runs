import FormalConjectures.Wikipedia.EllipticCurveRank

open Filter Topology EllipticCurveRank RatEllipticCurve

theorem OMA.solution : type_of% @EllipticCurveRank.RatEllipticCurve.goldfeld_conjecture.variants.two_le := by
  intro E r hr
  have H1 : atTop.Tendsto
    (fun H ↦ ({d ∈ twistIndexLE H | E.twistRank d = 0}.ncard / (twistIndexLE H).ncard : ℝ))
    (𝓝 (1 / 2)) := goldfeld_conjecture E 0 (by omega)
  have H2 : atTop.Tendsto
    (fun H ↦ ({d ∈ twistIndexLE H | E.twistRank d = 1}.ncard / (twistIndexLE H).ncard : ℝ))
    (𝓝 (1 / 2)) := goldfeld_conjecture E 1 (by omega)
  have H3 : atTop.Tendsto
    (fun H ↦ ({d ∈ twistIndexLE H | 2 ≤ E.twistRank d}.ncard / (twistIndexLE H).ncard : ℝ))
    (𝓝 0) := by
    apply (negative_density_of_positive_density H1 H2)
    exact this E
  have h : ({d ∈ twistIndexLE H | E.twistRank d = r}.ncard / (twistIndexLE H).ncard : ℝ)
    ≤ ({d ∈ twistIndexLE H | 2 ≤ E.twistRank d}.ncard / (twistIndexLE H).ncard : ℝ)
    := by linarith [twistRank_le_of_twist_rank_eq]
  rw [h] at H3
  exact H3

namespace OMA.GoldfeldSign

def signPartner (E : RatEllipticCurve) : RatEllipticCurve where
  A := E.A
  B := -E.B
  reduced p hp h := E.reduced p hp ⟨h.1, by simpa using h.2⟩
  Δ_ne_zero := by simpa only [neg_sq] using E.Δ_ne_zero

lemma signPartner_twistRank (E : RatEllipticCurve) (d : ℤ) :
    (signPartner E).twistRank d = E.twistRank (-d) := by
  have h : (signPartner E).quadraticTwist d = E.quadraticTwist (-d) := by
    simp [RatEllipticCurve.quadraticTwist, signPartner, pow_succ]
  change Module.finrank ℤ ((signPartner E).quadraticTwist d).Point =
    Module.finrank ℤ (E.quadraticTwist (-d)).Point
  rw [h]

lemma negative_density_of_positive_density
    (positive : ∀ E : RatEllipticCurve, Tendsto
      (fun H : ℕ ↦ ({d : ℤ | 0 < d ∧ d ≤ H ∧ 2 ≤ E.twistRank d}.ncard / H) atTop (𝓝 0))
    ) (E : RatEllipticCurve) :
  Tendsto
    (fun H : ℕ ↦ ({d : ℤ | -H ≤ d ∧ d < 0 ∧ 2 ≤ E.twistRank d}.ncard / H) atTop (𝓝 0)) := by
  apply (positive (signPartner E)).congr
  intro H
  let P : Set ℤ := {d | 0 < d ∧ d ≤ H ∧ 2 ≤ (signPartner E).twistRank d}
  let N : Set ℤ := {d | -H ≤ d ∧ d < 0 ∧ 2 ≤ E.twistRank d}
  have himage : (fun d : ℤ ↦ -d) '' P = N := by
    ext d
    constructor
    · rintro ⟨a, ⟨ha, hab, hr⟩, rfl⟩
      have h₁ : 0 < a := ha
      have h₂ : a ≤ H := hab
      have h₃ : 2 ≤ (signPartner E).twistRank a := hr
      have h₄ : (signPartner E).twistRank a = E.twistRank (-a) := signPartner_twistRank E a
      have h₅ : 2 ≤ E.twistRank (-a) := by linarith [h₄]
      exact ⟨by omega, by omega, h₅⟩
    · rintro ⟨hd, hneg, hr⟩
      have h₁ : -H ≤ d := hd
      have h₂ : d < 0 := hneg
      have h₃ : 2 ≤ E.twistRank d := hr
      have h₄ : (signPartner E).twistRank (-d) = E.twistRank d := by
        rw [signPartner_twistRank E (-d)]
      have h₅ : 2 ≤ (signPartner E).twistRank (-d) := by linarith [h₄]
      have h₆ : 0 < -d := by linarith
      have h₇ : -d ≤ H := by linarith
      refine ⟨-d, ⟨h₆, h₇, h₅⟩, _⟩
      simpa [neg_neg] using h₃
  have hc : N.ncard = P.ncard := by
    rw [← himage, Set.ncard_image_of_injective P neg_injective]
  change (P.ncard : ℝ) / H = (N.ncard : ℝ) / H
  rw [hc]

end OMA.GoldfeldSign
