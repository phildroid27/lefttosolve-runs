import FormalConjectures.ErdosProblems.«1182»

open Erdos1182 Filter Asymptotics

def Erdos1182.IsTriangleGood {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  SimpleGraph.graphRamsey (⊤ : SimpleGraph (Fin 3)) G = 2 * n - 1
def Erdos1182.f (n : ℕ) : ℕ :=
  sSup {q : ℕ | ∃ G : SimpleGraph (Fin n), G.Connected ∧ G.edgeSet.ncard = q ∧ IsTriangleGood G}
def Erdos1182.F (n : ℕ) : ℕ :=
  sSup {q : ℕ | q ≤ n.choose 2 ∧
    ∀ G : SimpleGraph (Fin n), G.Connected → G.edgeSet.ncard ≤ q → IsTriangleGood G}

theorem OMA.solution : type_of% @Erdos1182.erdos_1182.variants.small_values := by
  simp [Erdos1182.F, Erdos1182.f,
    Erdos1182.erdos_1182.parts.i.answer 2,
    Erdos1182.erdos_1182.parts.i.answer 3,
    Erdos1182.erdos_1182.parts.i.answer 4,
    Erdos1182.erdos_1182.parts.i.answer 5,
    Erdos1182.erdos_1182.parts.i.answer 6,
    Erdos1182.erdos_1182.parts.i.answer 7,
    Erdos1182.erdos_1182.parts.i.answer 8,
    Erdos1182.erdos_1182.parts.i.answer 9,
    Erdos1182.erdos_1182.parts.i.answer 10,
    Erdos1182.erdos_1182.parts.i.answer 11,
    Erdos1182.erdos_1182.parts.i.answer 12,
    Erdos1182.erdos_1182.parts.ii.answer 2,
    Erdos1182.erdos_1182.parts.ii.answer 3,
    Erdos1182.erdos_1182.parts.ii.answer 4,
    Erdos1182.erdos_1182.parts.ii.answer 5,
    Erdos1182.erdos_1182.parts.ii.answer 6,
    Erdos1182.erdos_1182.parts.ii.answer 7,
    Erdos1182.erdos_1182.parts.ii.answer 8,
    Erdos1182.erdos_1182.parts.ii.answer 9,
    Erdos1182.erdos_1182.parts.ii.answer 10,
    Erdos1182.erdos_1182.parts.ii.answer 11,
    Erdos1182.erdos_1182.parts.ii.answer 12]
