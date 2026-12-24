/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Tensor.Region.RegionBlock

/-!
# Edges crossing between two regions

An edge crosses between two regions when it is a boundary edge of both. For disjoint regions
this means that one endpoint lies in each of them.

Source: arXiv:1804.04964, Section 3, proof of Theorem 3, lines 1475--1500 of
`Papers/1804.04964/paper_normal.tex`.
-/

@[expose] public section

open ManyBody (Edge)

namespace TNLean
namespace PEPS

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}

/-- An original edge crosses between the regions `R` and `R'` when it is a boundary
edge of each. For disjoint `R`, `R'` this means exactly one endpoint lies in `R`
and the other in `R'`. -/
def IsCrossingEdge (_A : Tensor G d) (R R' : Finset V) (g : Edge G) : Prop :=
  ManyBody.IsRegionBoundaryEdge (G := G) R g ∧ ManyBody.IsRegionBoundaryEdge (G := G) R' g

/-- The single edge `e` between the red and the blue region, as a boundary edge of the red
region. -/
def singleBoundaryEdge (A : Tensor G d) (red blue : Finset V) (e : Edge G)
    (hsingle : ∀ g : Edge G, IsCrossingEdge (G := G) A red blue g ↔ g = e) :
    {f : Edge G // ManyBody.IsRegionBoundaryEdge (G := G) red f} :=
  ⟨e, ((hsingle e).mpr rfl).1⟩

end PEPS
end TNLean
