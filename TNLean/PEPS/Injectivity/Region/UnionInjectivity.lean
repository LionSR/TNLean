/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Injectivity.Region.NormalEdgeBlockingData
public import TNLean.PEPS.Injectivity.Region.UnionClosure
public import TNLean.PEPS.Injectivity.Region.DisjointUnionSetup

/-!
# Injectivity of the union of two injective region blocks

This file proves the union lemma of the normal PEPS Fundamental Theorem
(arXiv:1804.04964, Section 4, Lemma `injective_union`, lines 1324--1400 of
`Papers/1804.04964/paper_normal.tex`): the contraction of injective tensors over the
union of two disjoint injective regions is again injective. The load-bearing
instance is the union of the blue and complement blocks of a
`NormalEdgeBlockingData`, whose union is the set complement of the red block
(`univ \ red`). The three-block gauge chain needs the host block `univ \ red` to be
blocked-tensor injective, which this file supplies from injectivity of the blue and
complement blocks individually.

The proof is the source's two-step inverse application. Suppose a coefficient
family `c` annihilates the blocked-region weight family of `univ \ red`. Reading the
physical leg of `univ \ red` as a fused blue/complement pair
(`ThreeBlockGeometry.complPhysical`, a bijection onto `univ \ red` legs) and applying,
for each host boundary configuration, the pointwise blue smul-factorization
`ThreeBlockGeometry.regionInteriorBondProd_smul_regionBlockedWeight_complPhysical_blue`
rewrites the annihilation, as a function of the blue physical leg, as a blue-block combination
whose coefficients are the `c`-weighted complement coupling coefficients. Injectivity
of the blue block removes the blue part, leaving `c`-weighted complement coupling
coefficients that vanish for every complement physical leg and blue boundary
configuration. The complement coupling coefficient, read as a function of the
complement physical leg, factors through the complement block's blocked-region
weights; injectivity of the complement block then removes the remaining part, and
surjectivity of the host boundary label forces `c = 0`.

## References

- [Molnár, Garre-Rubio, Pérez-García, Schuch, Cirac, *Normal projected entangled
  pair states generating the same state*, arXiv:1804.04964, Section 4, Lemma
  `injective_union`, lines 1324--1400 of
  `Papers/1804.04964/paper_normal.tex`](https://arxiv.org/abs/1804.04964)
-/

@[expose] public section

open ManyBody (Edge)

open scoped BigOperators Matrix

namespace TNLean
namespace PEPS

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
variable {A : Tensor G d} {e : Edge G}

/-! ### Injectivity of the three constituent blocks -/

/-- The red block `B₁` of a `NormalEdgeBlockingData` is blocked-tensor injective.

Source: arXiv:1804.04964, Section 3, Lemma `inj_isomorph`, lines 355--486 of
`Papers/1804.04964/paper_normal.tex`. -/
theorem regionBlockedTensorInjective_red
    (D : NormalEdgeBlockingData (regionInjectivityDataOf (G := G) A) G e) :
    RegionBlockedTensorInjective (G := G) A D.red := by
  have h := D.red_injective
  rwa [regionInjectivityDataOf_isInjective] at h

/-- The blue block `B₂` of a `NormalEdgeBlockingData` is blocked-tensor injective.

Source: arXiv:1804.04964, Section 3, Lemma `inj_isomorph`, lines 355--486 of
`Papers/1804.04964/paper_normal.tex`. -/
theorem regionBlockedTensorInjective_blue
    (D : NormalEdgeBlockingData (regionInjectivityDataOf (G := G) A) G e) :
    RegionBlockedTensorInjective (G := G) A D.blue := by
  have h := D.blue_injective
  rwa [regionInjectivityDataOf_isInjective] at h

/-- The complement block `B₃` of a `NormalEdgeBlockingData` is blocked-tensor
injective. This is the separately invertible middle block disjoint from both edge
endpoints, the structural ingredient the two-block frame lacks.

Source: arXiv:1804.04964, Section 3, Lemma `inj_isomorph`, lines 355--486 of
`Papers/1804.04964/paper_normal.tex`. -/
theorem regionBlockedTensorInjective_complement
    (D : NormalEdgeBlockingData (regionInjectivityDataOf (G := G) A) G e) :
    RegionBlockedTensorInjective (G := G) A D.complement := by
  have h := D.complement_injective
  rwa [regionInjectivityDataOf_isInjective] at h

/-! ### Viewing edge blocking data as a bare three-block geometry

The union lemma is proved once over a bare `ThreeBlockGeometry`, in
`TNLean.PEPS.Injectivity.Region.DisjointUnion`. The
`NormalEdgeBlockingData`-parametrized theorems of this file are reformulations
that view the edge-centred red, blue, and complement blocks as that geometry
via `NormalEdgeBlockingData.toThreeBlockGeometry`.

A boundary edge of the host `univ \ red` has one endpoint in `univ \ red` and one
in `red`. The host-side endpoint lies in the blue block or in the complement block
(the two cover `univ \ red`). When it lies in blue the edge is a boundary edge of
the blue block (the red endpoint is outside blue); when it lies in complement the
edge is a boundary edge of the complement block (the red endpoint is outside
complement). A host boundary configuration is therefore the data of a blue
boundary configuration on the blue/red crossing edges and a complement boundary
configuration on the complement/red crossing edges, recombined by
`ThreeBlockGeometry.hostLabelFrom`. -/

/-- View the one-edge blocking data as a bare three-block geometry: the same
red, blue, and complement blocks, keeping only their pairwise disjointness and
the cover of the vertex set, and forgetting the injectivity witnesses and the
distinguished edge. -/
def NormalEdgeBlockingData.toThreeBlockGeometry
    (D : NormalEdgeBlockingData (regionInjectivityDataOf (G := G) A) G e) :
    ThreeBlockGeometry V where
  red := D.red
  blue := D.blue
  complement := D.complement
  red_disjoint_blue := D.red_disjoint_blue
  red_disjoint_complement := D.red_disjoint_complement
  blue_disjoint_complement := D.blue_disjoint_complement
  cover_univ := D.cover_univ

end PEPS
end TNLean
