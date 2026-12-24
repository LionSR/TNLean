/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Examples.Cluster.HoneycombCluster

/-! Edgewise contraction of six graph-state bonds with six outgoing legs.
The edge lists are parameters: identifying them with all the incidences of a
honeycomb face is a separate geometric step. -/

@[expose] public section

open scoped BigOperators
open ManyBody (Edge)

namespace TNLean.PEPS

variable {V : Type*} [LinearOrder V] (G : SimpleGraph V)

/-- Sum the six internal bond indices while fixing the six boundary indices.
Each factor is the same oriented leg used in graphStatePEPS.component. -/
noncomputable def sixBondContraction (inner outer : Fin 6 → Edge G)
    (site : Fin 6 → V) (s : V → Fin 2) (β : Fin 6 → Fin 2) : ℂ :=
  ∑ η : Fin 6 → Fin 2,
    (∏ i, graphStateLeg G (inner i).val.1 (inner i) (η i) (s (inner i).val.1) *
      graphStateLeg G (inner i).val.2 (inner i) (η i) (s (inner i).val.2)) *
    ∏ i, graphStateLeg G (site i) (outer i) (β i) (s (site i))

/-- Each contracted internal bond contributes the normalized controlled-Z sign.
The remaining factors are the six boundary identity or Hadamard entries. -/
theorem sixBondContraction_factor (inner outer : Fin 6 → Edge G)
    (site : Fin 6 → V) (s : V → Fin 2) (β : Fin 6 → Fin 2) :
    sixBondContraction G inner outer site s β =
      (∏ i, hadamardEntry (s (inner i).val.1) (s (inner i).val.2)) *
      ∏ i, graphStateLeg G (site i) (outer i) (β i) (s (site i)) := by
  classical
  unfold sixBondContraction
  rw [← Finset.sum_mul, ← Fintype.prod_sum (fun (i : Fin 6) (b : Fin 2) =>
    graphStateLeg G (inner i).val.1 (inner i) b (s (inner i).val.1) *
      graphStateLeg G (inner i).val.2 (inner i) b (s (inner i).val.2))]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  have h : (inner i).val.1 ≠ (inner i).val.2 := (inner i).property.1.ne
  simp [graphStateLeg, h]

end TNLean.PEPS

namespace TNLean.PEPS.HoneycombFace

instance fact_one_lt_six : Fact (1 < 6) := ⟨by decide⟩
instance fact_one_lt_four : Fact (1 < 4) := ⟨by decide⟩

/-- Site type of the concrete `6 × 4` brick-wall honeycomb torus. -/
abbrev Site := TorusVertex 6 4

/-- The brick-wall honeycomb graph on the concrete `6 × 4` torus. -/
abbrev graph := honeycombGraph 6 4

/-- Counterclockwise boundary, starting at the lower left corner. -/
def vertex : Fin 6 → Site := ![(0,0), (1,0), (2,0), (2,1), (1,1), (0,1)]

/-- Endpoint outside the face, in the same cyclic order. -/
def exterior : Fin 6 → Site := ![(5,0), (1,3), (3,0), (3,1), (1,2), (5,1)]

/-- Orient an adjacent pair of torus sites as an undirected bond of `graph`. -/
def bond (a b : Site) (h : graph.Adj a b) : Edge graph :=
  if hab : a < b then ⟨(a,b), hab, h⟩
  else ⟨(b,a), lt_of_le_of_ne (le_of_not_gt hab) (Ne.symm h.ne), h.symm⟩

end TNLean.PEPS.HoneycombFace
