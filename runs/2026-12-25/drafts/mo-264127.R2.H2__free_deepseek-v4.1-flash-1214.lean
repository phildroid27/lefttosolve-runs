import OMAReductions.R_mo_264127_R2
import Mathlib

open OMA
open OMA.R_mo_264127_R2

theorem OMA.solution : OMA.R_mo_264127_R2.H2 := by
  intro V G hG d hd S i j hij hS hnc hp t ht
  have hclique : S_mo_264127.clique (fun x y => G.Adj ↑x ↑y) i = S
    by rw [S_mo_264127.clique_def, hS]
  have hcomp : S_mo_264127.prob (fun x y => G.Adj ↑x ↑y) i j t ≤
    S_mo_264127.prob (S_mo_264127.clique (fun x y => G.Adj ↑x ↑y) i) i j t
    by norm_num
  exact this
