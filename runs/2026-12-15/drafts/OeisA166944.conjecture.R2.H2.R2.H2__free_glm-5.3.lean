import OMAReductions.R_OeisA166944_conjecture_R2_H2_R2

-- Step OeisA166944.conjecture.R2.H2.R2.H2: hypothesis H2 of reduction OeisA166944.conjecture.R2.H2.R2
-- Credit: @phildroid27

namespace OMA.OeisA166944H2

open Finset

/-- The doubly filtered set is contained in the ambient interval, so its
cardinality is bounded by the interval's cardinality. -/
private lemma card_filter_le_interval (r : ℕ) (d : ℕ → ℕ) (t : ℕ) :
    ((((Finset.Ioc (r + 2) (2 * r)).filter (fun n => 1 < d n)).filter
        (fun n => n % 2 ≠ 0)).filter (fun n => d n ≤ t)).card ≤
      (Finset.Ioc (r + 2) (2 * r)).card := by
  refine le_trans (Finset.card_filter_le _ _) ?_
  refine le_trans (Finset.card_filter_le _ _) ?_
  exact Finset.card_filter_le _ _

/-- Cardinality of the half-open interval `(r+2, 2r]` is `r - 2`. -/
private lemma card_Ioc (r : ℕ) (hr : 2 ≤ r) :
    (Finset.Ioc (r + 2) (2 * r)).card = r - 2 := by
  rw [Finset.card_Ioc]
  omega

end OMA.OeisA166944H2

theorem OMA.solution : OMA.R_OeisA166944_conjecture_R2_H2_R2.H2 := by
  intro r hr hd
  dsimp only
  refine le_trans (OMA.OeisA166944H2.card_filter_le_interval r _ _) ?_
  rw [OMA.OeisA166944H2.card_Ioc r (by omega)]
  omega
