/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

/-!
# The fundamental theorem of injective projected entangled pair states, stated using only Mathlib

Every vertex `v` of a finite simple graph carries a tensor `A v` with one virtual index for each
edge at `v` and one physical index. Contracting the virtual indices along the edges gives the
projected entangled pair state (PEPS) of the tensors. The PEPS is injective if every `A v` is
injective as a map from its virtual space to its physical space.

A gauge puts an invertible matrix on every edge. It acts on the tensor at one end of the edge by
this matrix, and on the tensor at the other end by the transpose of its inverse.

* On a connected graph, two injective PEPS have the same state if and only if a gauge takes the
  tensors of the first to those of the second. The bond dimensions are not assumed equal.
* On an arbitrary finite graph the same holds up to one scalar for each vertex, where the scalars
  have product one.
* Two gauges act in the same way on an injective PEPS if and only if they differ by one nonzero
  scalar for each edge, and at each vertex the scalars of its edges, inverted at one of the two ends
  of each edge, have product one.

Reference: Molnár, Garre-Rubio, Pérez-García, Schuch and Cirac, arXiv:1804.04964, Section 3,
the theorem labelled `thm:inj` on injective PEPS: "Two injective PEPS -- defined on a graph that
does not contain double edges and self-loops -- generate the same state if and only if the
generating tensors are related with a local gauge. These gauges are unique up to a multiplicative
constant."
-/

@[expose] public section

open Matrix

namespace PEPSFundamentalTheorem

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D D' : G.edgeSet → ℕ} {d : V → ℕ}

/-- The edges at the vertex `v`. -/
abbrev Star (G : SimpleGraph V) (v : V) : Type _ :=
  {e : G.edgeSet // v ∈ e.val}

/-- The tensors of a PEPS on `G`, with bond dimension `D e` on the edge `e` and physical dimension
`d v` at the vertex `v`: one tensor for each vertex, with a virtual index for each edge at it. -/
abbrev Tensors (G : SimpleGraph V) (D : G.edgeSet → ℕ) (d : V → ℕ) : Type _ :=
  ∀ v, (∀ e : Star G v, Fin (D e.val)) → Fin (d v) → ℂ

/-- The coefficient at `σ` of the state of a PEPS: the sum over one virtual index for each edge of
the product of the tensor entries. -/
def state (A : Tensors G D d) (σ : ∀ v, Fin (d v)) : ℂ :=
  ∑ η : ∀ e, Fin (D e), ∏ v, A v (fun e ↦ η e.val) (σ v)

/-- A PEPS is injective if its bond spaces are not zero and every tensor is injective as a linear
map from the virtual space to the physical space.

**Local fix (positive bond spaces):** Includes the source's implicit convention that every bond
dimension is positive (`∀ e, 0 < D e`); documented in
`docs/paper-gaps/peps_injective_ft_section3_route.tex`. -/
def IsInjective (A : Tensors G D d) : Prop :=
  (∀ e, 0 < D e) ∧ ∀ v, LinearIndependent ℂ (A v)

/-- A matrix at each end of each edge. -/
abbrev EndMatrices (G : SimpleGraph V) (D' D : G.edgeSet → ℕ) : Type _ :=
  ∀ v, ∀ e : Star G v, Matrix (Fin (D' e.val)) (Fin (D e.val)) ℂ

/-- The matrices `X` are a gauge if on every edge the matrices at its two ends `u` and `w` are
invertible and each is the transpose of the inverse of the other. -/
def IsGauge (X : EndMatrices G D' D) : Prop :=
  ∀ (e : G.edgeSet) (u w : V) (hu : u ∈ e.val) (hw : w ∈ e.val), u ≠ w →
    X u ⟨e, hu⟩ * (X w ⟨e, hw⟩)ᵀ = 1 ∧ (X u ⟨e, hu⟩)ᵀ * X w ⟨e, hw⟩ = 1

/-- The action of the matrices `X` on the virtual indices of the tensors `A`. -/
def act (X : EndMatrices G D' D) (A : Tensors G D d) : Tensors G D' d :=
  fun v η s ↦ ∑ ξ, (∏ e, X v e (η e) (ξ e)) * A v ξ s

/-- **Fundamental theorem of injective PEPS.** On a connected graph, two injective PEPS have the
same state if and only if a gauge takes the tensors of the first to those of the second.

Source: arXiv:1804.04964, Section 3, theorem `thm:inj`, first sentence.

**Local fix (connected graph):** The source does not state that `G` is connected; on two vertices
without an edge the claim is false without `G.Connected`. Documented in
`docs/paper-gaps/peps_gaugeConsistency_connectivity_gap.tex`. -/
theorem state_eq_iff_exists_gauge (hG : G.Connected) {A : Tensors G D d} {B : Tensors G D' d}
    (hA : IsInjective A) (hB : IsInjective B) :
    state A = state B ↔ ∃ X : EndMatrices G D' D, IsGauge X ∧ B = act X A := by
  sorry

/-- **Fundamental theorem of injective PEPS on an arbitrary graph.** Two injective PEPS have the
same state if and only if a gauge takes the tensors of the first to those of the second up to one
scalar for each vertex, and the scalars have product one.

Source: arXiv:1804.04964, Section 3, theorem `thm:inj`, first sentence, with the constants `λ_i` of
the paragraph before it, which on a connected graph can be absorbed into the gauge. -/
theorem state_eq_iff_exists_gauge_smul {A : Tensors G D d} {B : Tensors G D' d}
    (hA : IsInjective A) (hB : IsInjective B) :
    state A = state B ↔ ∃ (X : EndMatrices G D' D) (c : V → ℂ),
      IsGauge X ∧ ∏ v, c v = 1 ∧ ∀ v, B v = c v • act X A v := by
  sorry

/-- **Uniqueness of the gauge.** Two gauges act in the same way on an injective PEPS if and only if
they differ by scalars `c v e` which are inverse to each other at the two ends of each edge and
have product one at each vertex.

Source: arXiv:1804.04964, Section 3, theorem `thm:inj`, second sentence.

**Local fix (edge scalars and vertex product condition):** Replaces the source's "unique up to a
multiplicative constant" with one nonzero scalar per edge (inverted at opposite ends) whose
product at each vertex is `1`. Documented in `docs/paper-gaps/peps_gauge_edge_scalars.tex`. -/
theorem act_eq_act_iff {A : Tensors G D d} (hA : IsInjective A) {X Y : EndMatrices G D' D}
    (hX : IsGauge X) (hY : IsGauge Y) :
    act X A = act Y A ↔ ∃ c : ∀ v, Star G v → ℂ,
      (∀ v e, X v e = c v e • Y v e) ∧ (∀ v, ∏ e, c v e = 1) ∧
        ∀ (e : G.edgeSet) (u w : V) (hu : u ∈ e.val) (hw : w ∈ e.val), u ≠ w →
          c u ⟨e, hu⟩ * c w ⟨e, hw⟩ = 1 := by
  sorry

end PEPSFundamentalTheorem
