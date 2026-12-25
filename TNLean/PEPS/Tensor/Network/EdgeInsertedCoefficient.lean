/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Defs
public import TNLean.PEPS.Tensor.Network.Defs

/-!
# The PEPS coefficient with a matrix inserted on one edge

A matrix `N` is inserted on an edge `e = (u, v)` by letting the two ends of `e` carry
independent indices `i`, `k`, weighted by `N i k`, while every other edge carries one summed
index: `C_A(e, N; σ) = ∑ i k ζ, N i k * ∏ w, A_w(…; σ_w)`.

## References

- [Molnár, Garre-Rubio, Pérez-García, Schuch, Cirac, *Normal projected entangled pair states
  generating the same state*, arXiv:1804.04964, Section 3](https://arxiv.org/abs/1804.04964)
-/

@[expose] public section

open ManyBody (Edge)

namespace TNLean
namespace PEPS

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}

omit [Fintype V] [DecidableRel G.Adj] in
theorem edgeLeft_ne_edgeRight (e : Edge G) : e.val.1 ≠ e.val.2 :=
  ne_of_lt e.property.1

/-- A vertex-indexed assignment of virtual indices to each incident edge, before
imposing any edge compatibility. This is the per-vertex local data summed over in
the gauged contraction; on the open edge the two endpoints may carry different
indices. -/
abbrev OpenLocalConfig (A : Tensor G d) : Type _ :=
  (v : V) → (ie : IncidentEdge G v) → Fin (A.bondDim ie.val)

/-- Virtual configurations on all edges except the distinguished one. -/
abbrev EdgeComplementConfig (A : Tensor G d) (e : Edge G) : Type _ :=
  (f : {f : Edge G // f ≠ e}) → Fin (A.bondDim f.val)

/-- Rebuild a local configuration from the two open edge indices and a free
configuration on every other edge. -/
noncomputable def localOfDoubled (A : Tensor G d) (e : Edge G)
    (i k : Fin (A.bondDim e)) (ζ : EdgeComplementConfig (G := G) A e) :
    OpenLocalConfig (G := G) A :=
  fun v ie =>
    if h : ie.val = e then
      if v = e.val.1 then Fin.cast (by rw [h]) i else Fin.cast (by rw [h]) k
    else ζ ⟨ie.val, h⟩

open scoped Classical in
/-- The PEPS coefficient with the matrix `N` inserted on the edge `e`: the two ends of `e` carry
the indices `i`, `k` of `N`, and every other edge carries one summed index.

Source: arXiv:1804.04964, Section 3, `eq:inj_equal_edge`, lines 1037--1065 of
`Papers/1804.04964/paper_normal.tex`. -/
noncomputable def edgeInsertedCoeff (A : Tensor G d) (e : Edge G) (σ : V → Fin d)
    (N : Matrix (Fin (A.bondDim e)) (Fin (A.bondDim e)) ℂ) : ℂ :=
  ∑ x : Fin (A.bondDim e) × Fin (A.bondDim e) × EdgeComplementConfig (G := G) A e,
    N x.1 x.2.1 *
      ∏ v : V, A.component v (localOfDoubled (G := G) A e x.1 x.2.1 x.2.2 v) (σ v)

end PEPS
end TNLean
