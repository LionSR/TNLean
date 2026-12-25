/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Graph.Holonomy.RegularRegionCycleHolonomy
import Mathlib.Tactic.Group

/-!
# Holonomy of walks along a region tree

The inclusion of a walk of the induced graph of a region in the ambient graph preserves its
holonomy. A walk along a rooted spanning tree of the region has as holonomy the quotient of the
normalized tree gauges at its endpoints.

Source: Schuch, Cirac, and Pérez-García, arXiv:1001.3807, seam deformation,
lines 1622–1647, and accessible complement cycle records, lines 1935–1990.

## References

- [arXiv:1001.3807](https://arxiv.org/abs/1001.3807) -- N. Schuch, J. I. Cirac,
  D. Pérez-García, *PEPS as ground states: degeneracy and topology*
-/

@[expose] public section

open ManyBody (Edge)

namespace TNLean.PEPS

variable {V : Type*} [LinearOrder V] {Γ : SimpleGraph V}
variable {G : Type*} [Group G]

/-- An induced-region walk has the same native holonomy after inclusion in
its ambient graph. Source: SCP10, actual region routes, lines 1935–1990. -/
theorem regularWalkHolonomy_inducedWalk (R : Finset V) (u : Edge Γ → G)
    {v w : {v : V // v ∈ R}} (p : (Γ.induce (R : Set V)).Walk v w) :
    regularWalkHolonomy (regularRegionInternalOperators R u) p =
      regularWalkHolonomy u (p.map (SimpleGraph.Embedding.induce (R : Set V)).toHom) := by
  have hstep {v w : {v : V // v ∈ R}} (h : (Γ.induce (R : Set V)).Adj v w) :
      regularDirectedTransport (regularRegionInternalOperators R u) h =
        regularDirectedTransport u
          ((SimpleGraph.Embedding.induce (R : Set V)).toHom.map_adj h) := by
    unfold regularDirectedTransport regularRegionInternalOperators ManyBody.Edge.ofAdj
    split_ifs <;> first | rfl | contradiction
  induction p with
  | nil => simp only [SimpleGraph.Walk.map_nil, regularWalkHolonomy_nil]
  | cons h p ih =>
    rw [SimpleGraph.Walk.map_cons, regularWalkHolonomy_cons,
      regularWalkHolonomy_cons, ih, hstep]

/-- The inclusion of a tree in a region into the whole graph. -/
def regionTreeHom (R : Finset V) (T : SimpleGraph {v : V // v ∈ R})
    (hT : T ≤ Γ.induce (R : Set V)) : T →g Γ where
  toFun := Subtype.val
  map_rel' := fun {_ _} h => hT h

/-- The unique tree path, read as an actual walk of the ambient graph.
Source: SCP10, tree blocking and boundary routes, lines 1765–1920 and 1935–1990. -/
noncomputable def regularRegionTreeWalk (R : Finset V)
    (T : SimpleGraph {v : V // v ∈ R}) (hT : T ≤ Γ.induce (R : Set V))
    (htree : T.IsTree) (v w : {v // v ∈ R}) : Γ.Walk v.val w.val :=
  (Classical.choose (htree.connected.exists_isPath v w)).map (regionTreeHom R T hT)

variable [Fintype G]

private theorem treeWalk_holonomy (R : Finset V)
    (T : SimpleGraph {v : V // v ∈ R}) [DecidableRel T.Adj]
    (hT : T ≤ Γ.induce (R : Set V)) (htree : T.IsTree) (o : {v // v ∈ R})
    (u : Edge Γ → G) {v w : {v // v ∈ R}} (p : T.Walk v w) :
    regularWalkHolonomy u (p.map (regionTreeHom R T hT)) =
      (regularRegionTreeGauge R T hT htree o u).val w *
        ((regularRegionTreeGauge R T hT htree o u).val v)⁻¹ := by
  have hstep {v w : {v // v ∈ R}} (h : T.Adj v w) (hΓ : Γ.Adj v.val w.val) :
      regularDirectedTransport u hΓ =
        (regularRegionTreeGauge R T hT htree o u).val w *
          ((regularRegionTreeGauge R T hT htree o u).val v)⁻¹ := by
    rcases lt_or_gt_of_ne hΓ.ne with hvw | hwv
    · rw [regularDirectedTransport_of_lt u hΓ hvw]
      exact (regularRegionTreeGauge_gradient R T hT htree o u
        ⟨⟨(v.val, w.val), hvw, hT h⟩, v.property, w.property⟩ h).symm
    · rw [regularDirectedTransport_of_gt u hΓ hwv]
      simpa only [mul_inv_rev, inv_inv] using congrArg (fun z : G => z⁻¹)
        (regularRegionTreeGauge_gradient R T hT htree o u
          ⟨⟨(w.val, v.val), hwv, hT h.symm⟩, w.property, v.property⟩ h.symm).symm
  induction p with
  | nil => simp only [SimpleGraph.Walk.map_nil, regularWalkHolonomy_nil, mul_inv_cancel]
  | cons h p ih =>
    rw [SimpleGraph.Walk.map_cons, regularWalkHolonomy_cons, ih]
    simp only [regionTreeHom]
    rw [hstep h]
    group

/-- Tree transport is the endpoint gradient of the normalized native gauge.
Source: SCP10, tree blocking, lines 1765–1920. -/
theorem regularRegionTreeWalk_holonomy (R : Finset V)
    (T : SimpleGraph {v : V // v ∈ R}) [DecidableRel T.Adj]
    (hT : T ≤ Γ.induce (R : Set V)) (htree : T.IsTree) (o : {v // v ∈ R})
    (u : Edge Γ → G) (v w : {v // v ∈ R}) :
    regularWalkHolonomy u (regularRegionTreeWalk R T hT htree v w) =
      (regularRegionTreeGauge R T hT htree o u).val w *
        ((regularRegionTreeGauge R T hT htree o u).val v)⁻¹ :=
  treeWalk_holonomy R T hT htree o u _

variable [Fintype V]

end TNLean.PEPS
