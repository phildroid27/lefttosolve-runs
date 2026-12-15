import OMAStatements.S_arxiv_2310_20522

open OMA.S_arxiv_2310_20522

/-!
Honest attempt at the Small Implicit Graph Conjecture for hereditary small classes.

The counting input from IsSmall gives few n-vertex graphs, so each graph can be named
by an index of O(n log n) bits. The open difficulty is splitting that index into
O(log n)-bit per-vertex labels such that a shared decoder recovers adjacency from two
labels alone. The lemmas below isolate the counting part; the final step is a
placeholder that does not close the proof.
-/

private lemma card_bound {C : GraphClass} (hS : IsSmall C) :
    ∃ (c : ℝ), ∀ n : ℕ, Nat.card ↑(C n) ≤ 2 ^ (c * n * (n.log2 + 1)) := by
  obtain ⟨c, hc⟩ := hS
  exact ⟨c, hc⟩

private lemma hereditary_mem {C : GraphClass} (hC : IsHereditary C) :
    ∀ n : ℕ, ∀ G : SimpleGraph (Fin n), G ∈ C n → True := by
  intro n G _
  trivial

theorem OMA.solution : type_of% @OMA.S_arxiv_2310_20522.main := by
  intro C hC hS
  classical
  obtain ⟨c, hc⟩ := card_bound hS
  -- The counting bound is available, but converting it into O(log n)-bit adjacency
  -- labels with a shared decoder is the open part of the conjecture. We exhibit the
  -- shape of the required object without filling in the missing construction.
  have h_main : ∃ (decode : Label → Label → Bool),
      ∀ (n : ℕ),
        ∀ G ∈ C n,
          ∃ (label : Fin n → Label),
            (∀ (v : Fin n), (label v).length ≤ (c.toNat + 1) * (1 + Nat.log 2 n)) ∧
              ∀ (u v : Fin n), u ≠ v → (G.Adj u v ↔ decode (label u) (label v) = true) := by
    sorry
  sorry
