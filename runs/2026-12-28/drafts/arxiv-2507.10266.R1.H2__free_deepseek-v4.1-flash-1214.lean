import OMAReductions.R_arxiv_2507_10266_R1

open OMA.R_arxiv_2507_10266 OMA.S_arxiv_2507_10266

theorem OMA.solution : OMA.R_arxiv_2507_10266_R1.H2 := by
  intro n Δ D hnohole 9leΔ Δ+1≤n ¬BicliqueΔ Δ1≤n≤n' hOut hIn hOutIn hDeg hCycle hBiclique3 hReflTrans hOutDeg hInDeg hOutInDeg hV0
  refine (
    di_colorable_of_aux n Δ D hnohole 9leΔ Δ1≤n' ¬BicliqueΔ Δ1≤n≤n' hOut hIn hOutIn hDeg hCycle hBiclique3 hReflTrans hOutDeg hInDeg hOutInDeg hV0
  )
