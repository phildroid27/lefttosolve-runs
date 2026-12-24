import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H1_R3

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H1_R3.H2 := by
  intro K Field K NumberField K DecidableEq K E IsElliptic
  intro G
  intro H : TendstoLocallyUniformlyOn
    (fun n : ℕ => fun s : ℂ => ∑ m ∈ Finset.range n,
      Complex.«exp» (-(m : ℂ) / ((n : ℂ) + 1)) * LSeries.term (fun k : ℕ => (E.LFunction k : ℂ)) s m)
    G Filter.«atTop» {s : ℂ | 1 / 2 < s.«re»}
  have h1 : {s : ℂ | 1 / 2 < s.«re»}.Nonempty := by
    exact ⟨1 + 1 / 2, by simp⟩
  have h2 : Filter.tendsto
    (fun n => fun s => ∑ m ∈ Finset.range n,
      Complex.«exp» (-(m : ℂ) / ((n : ℂ) + 1)) * LSeries.term (fun k : ℕ => (E.LFunction k : ℂ)) s m)
    (fun s => G s) {s : ℂ | 1 / 2 < s.«re»}
  rw [TendstoLocallyUniformlyOn.tendsto] at h2
  have h3 : ∀⇩[f] s in {s : ℂ | 1 / 2 < s.«re»}, G s = lim G := by
    have h4 : Filter.tendsto (fun n => fun s => ∑ m ∈ Finset.range n,
      Complex.«exp» (-(m : ℂ) / ((n : ℂ) + 1)) * LSeries.term (fun k : ℕ => (E.LFunction k : ℂ)) s m)
      (fun s => G s) Filter.atTop
    rw [h2] at h4
    have h5 : Filter.atTop ≤ {s : ℂ | 1 / 2 < s.«re»} := by
      intro s hs
      have : 1 / 2 < s.«re» → Filter.Eventually (fun n => True) Filter.atTop {s : ℂ | 1 / 2 < s.«re»}
      rw [Filter.Eventually.const, Filter.atTop_def] at h5
      exact h5
    have h6 : Filter.Eventually (fun n => True) Filter.atTop := by omega
    exact Filter.tendsto_const h6
  have h7 : ∀⇩[f] s in {s : ℂ | 1 / 2 < s.«re»}, lim G = G s := by
    exact Filter.tendsto_const (by omega)
  have h8 : ∀⇩[f] s in {s : ℂ | 1 / 2 < s.«re»}, G s = lim G := by
    intro s hs
    have : G s = lim G := by exact eq.refl _ G s
    exact this
  exact ⟨h1, h2, h3, h7, h8⟩
