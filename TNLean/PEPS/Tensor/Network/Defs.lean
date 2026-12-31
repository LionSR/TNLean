/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Graph.Region.EdgeMapSubgraph
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

/-!
# PEPS definitions on finite simple graphs

This file introduces the finite-graph PEPS tensor objects.
The index types (`VirtualConfig`, the incident edges `IncidentEdge` of
`TNLean/PEPS/Graph/Region/EdgeMapSubgraph.lean`, and the oriented edges
`ManyBody.Edge` from QICLean) are the combinatorial index sets for PEPS tensors
on a finite simple graph.

## Design note on decidability

We keep `[DecidableRel G.Adj]` explicit (rather than deriving locally) because
edge/incident-edge index types are subtypes over adjacency and are used in
finite sums/products. Keeping adjacency decidable at module scope makes
instance synthesis for `Fintype` predictable.
-/

@[expose] public section

open ManyBody (Edge)

open scoped BigOperators

namespace TNLean
namespace PEPS

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- A PEPS tensor family with one physical index per vertex and edge-dependent
virtual bond dimensions. -/
structure Tensor (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) where
  bondDim : Edge G → ℕ
  component : (v : V) → ((ie : IncidentEdge G v) → Fin (bondDim ie.val)) → Fin d → ℂ

variable {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}

/-- A global assignment of virtual indices to all edges. -/
abbrev VirtualConfig (A : Tensor G d) : Type _ :=
  (e : Edge G) → Fin (A.bondDim e)

instance instFintypeVirtualConfig (A : Tensor G d) : Fintype (VirtualConfig A) :=
  inferInstance

/-- PEPS state coefficient for a physical configuration `σ`, obtained by
contracting all virtual indices. -/
noncomputable def stateCoeff (A : Tensor G d) (σ : V → Fin d) : ℂ :=
  ∑ η : VirtualConfig A,
    ∏ v : V, A.component v (fun ie => η ie.val) (σ v)

/-- Two PEPS tensors represent the same state when all coefficients agree. -/
def SameState (A B : Tensor G d) : Prop :=
  ∀ σ : V → Fin d, stateCoeff A σ = stateCoeff B σ

/-- `SameState` is symmetric: it is equality of all state coefficients. -/
theorem SameState.symm {A B : Tensor G d} (hAB : SameState A B) : SameState B A :=
  fun σ => (hAB σ).symm

/-- Vertex-wise injectivity: at each vertex `v`, the family of physical vectors
`η ↦ A.component v η` (indexed by virtual configurations on the incident edges)
is linearly independent in `Fin d → ℂ`.

This matches the paper's definition (arXiv:1804.04964 Section 3, line 979):
> *"all tensors interpreted as maps from the virtual space to the physical one
> are injective"*

interpreted linear-algebraically: extending `A.component v` by linearity to a
map from the free `ℂ`-vector space on virtual configurations into the physical
space `ℂ^d`, that map has trivial kernel iff the family `A.component v` is
linearly independent.

The condition `Function.Injective (A.component v)`, distinct physical vectors for
distinct virtual configurations, is strictly weaker, and under it the gauge of a PEPS
need not be unique up to a scalar. -/
def IsVertexInjective (A : Tensor G d) : Prop :=
  ∀ v : V, LinearIndependent ℂ (A.component v)

/-- An injective PEPS tensor in the sense of arXiv:1804.04964, Section 3: every
vertex tensor is injective as a map from its virtual space to the physical space
(`Papers/1804.04964/paper_normal.tex:979--981`), and every virtual bond space is
nonzero.

**Local fix (nonzero virtual spaces):** the source never names the second
condition, but Section 3 uses it throughout, for instance when it picks reference
virtual configurations and full matrix algebras on the bonds. The generic
`Tensor` admits zero-dimensional bonds, and on such a bond the state vanishes and
vertex injectivity holds vacuously, so the source's conclusions fail. The
convention is carried here once; `IsVertexInjective` alone keeps zero bonds for
the blocked, coarse and transported tensors of the proofs. Documented in
`docs/paper-gaps/peps_injective_ft_section3_route.tex`. -/
structure Tensor.IsInjective (A : Tensor G d) : Prop where
  /-- Every vertex tensor is injective (`paper_normal.tex:979--981`). -/
  isVertexInjective : IsVertexInjective A
  /-- Every virtual bond space is nonzero, the standing convention of
  arXiv:1804.04964, Section 3. -/
  bondDim_pos : ∀ e : Edge G, 0 < A.bondDim e

/-! ### Reindexing the bond dimensions -/

/-- Reindex a PEPS tensor along a bond-dimension equality, producing a tensor
whose bond dimensions are the left side of the equality. -/
noncomputable def reindexTensor (B : Tensor G d) {bd : Edge G → ℕ}
    (h : bd = B.bondDim) : Tensor G d where
  bondDim := bd
  component v η σ := B.component v (fun ie => Fin.cast (congr_fun h ie.val) (η ie)) σ

omit [Fintype V] in
@[simp] theorem reindexTensor_bondDim (B : Tensor G d) {bd : Edge G → ℕ}
    (h : bd = B.bondDim) : (reindexTensor (G := G) B h).bondDim = bd := rfl

omit [Fintype V] in
@[simp] theorem reindexTensor_component (B : Tensor G d) {bd : Edge G → ℕ}
    (h : bd = B.bondDim) (v : V)
    (η : (ie : IncidentEdge G v) → Fin (bd ie.val)) (σ : Fin d) :
    (reindexTensor (G := G) B h).component v η σ =
      B.component v (fun ie => Fin.cast (congr_fun h ie.val) (η ie)) σ := rfl

/-- The two endpoints of a graph edge, as a region. -/
abbrev edgePairRegion (e : Edge G) : Finset V := {e.val.1, e.val.2}

end PEPS
end TNLean
