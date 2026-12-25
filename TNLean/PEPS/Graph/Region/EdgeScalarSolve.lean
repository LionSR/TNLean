/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Graph.Region.EdgeMapSubgraph
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Group.Subgroup.Finite

/-!
# Edge-scalar solve on a connected graph

This file proves the combinatorial heart of the absorption step in the
Fundamental Theorem for injective PEPS (arXiv:1804.04964, Section 3): on a
connected simple graph, a family of vertex scalars whose product is `1` can be
realized as the oriented incidence product of a family of edge scalars.

Concretely, for a vertex `v` and an edge `e` incident to `v`, the *oriented
endpoint contribution* of an edge scalar `s e` is `s e` when `v` is the lower
endpoint of `e` (`e.1.1 = v`) and `(s e)⁻¹` when `v` is the upper endpoint.
The main result `exists_edgeScalars_of_connected` states that for a connected
graph and any `t : V → ℂˣ` with `∏ v, t v = 1` there is `s : Edge G → ℂˣ` whose
oriented incidence product at every vertex `v` equals `t v`.

This is the spanning-tree coboundary step recorded in
`docs/paper-gaps/peps_gaugeConsistency_connectivity_gap.tex`: the oriented
incidence product of any edge-scalar family has product `1` over all vertices,
so the constraint `∏ v, t v = 1` is exactly the solvability condition on a
connected graph.

The oriented incidence products form a subgroup of the vertex-scalar families. It
contains `c` at one end of an edge times `c⁻¹` at the other end, hence at any two
vertices of a connected graph, and these families generate those of product `1`.
-/

@[expose] public section

open ManyBody (Edge)

open scoped BigOperators
open SimpleGraph

namespace TNLean
namespace PEPS

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The oriented endpoint contribution of an edge scalar `s` at a vertex `v`
along an incident edge `ie`: `s` at the lower endpoint, `s⁻¹` at the upper. -/
def edgeScalarUnit (s : Edge G → ℂˣ) (v : V) (ie : IncidentEdge G v) : ℂˣ :=
  if ie.val.val.1 = v then s ie.val else (s ie.val)⁻¹

/-- The oriented incidence product of an edge-scalar family at a vertex. -/
noncomputable def orientedIncidence (s : Edge G → ℂˣ) (v : V) : ℂˣ :=
  ∏ ie : IncidentEdge G v, edgeScalarUnit (G := G) s v ie

/-! ### Necessity: the global product of oriented incidences is `1`

The oriented incidence product cancels each edge scalar against its own inverse
across the edge's two endpoints, so the product over all vertices is `1`. This
is the solvability obstruction recorded in
`docs/paper-gaps/peps_gaugeConsistency_connectivity_gap.tex`: any family that is
the oriented incidence product of edge scalars necessarily has product `1`. -/

/-- **Necessity of the product-one condition.** For any edge-scalar family, the
product of the oriented incidences over all vertices is `1`. -/
theorem prod_orientedIncidence_eq_one (s : Edge G → ℂˣ) :
    (∏ v : V, orientedIncidence (G := G) s v) = 1 := by
  simp only [orientedIncidence]
  rw [prod_incident_eq_prod_edge]
  refine Finset.prod_eq_one fun e _ ↦ ?_
  simp [edgeScalarUnit, edgeLeftIncident, edgeRightIncident, e.property.1.ne]

/-! ### Existence: solving the oriented incidence equation -/

/-- The scalar `c` on a single edge has incidence `c` at the lower endpoint, `c⁻¹` at the upper
endpoint, and `1` elsewhere. -/
private theorem orientedIncidence_mulSingle (e : Edge G) (c : ℂˣ) :
    orientedIncidence (G := G) (Pi.mulSingle e c) =
      Pi.mulSingle e.val.1 c * (Pi.mulSingle e.val.2 c)⁻¹ := by
  have hne : e.val.1 ≠ e.val.2 := e.property.1.ne
  funext v
  by_cases hv : e.val.1 = v ∨ e.val.2 = v
  · rw [orientedIncidence, Fintype.prod_eq_single (⟨e, hv⟩ : IncidentEdge G v) fun ie hie ↦ by
      have : ie.val ≠ e := fun h ↦ hie (Subtype.ext h)
      simp [edgeScalarUnit, this]]
    rcases hv with rfl | rfl <;> simp [edgeScalarUnit, hne, hne.symm]
  · have hv' := not_or.mp hv
    rw [orientedIncidence, Finset.prod_eq_one fun ie _ ↦ by
      have : ie.val ≠ e := fun h ↦ hv (h ▸ ie.property)
      simp [edgeScalarUnit, this]]
    simp [Ne.symm hv'.1, Ne.symm hv'.2]

/-- **Edge-scalar solve on a connected graph.** For a connected simple graph and
any vertex-scalar family `t : V → ℂˣ` whose product over all vertices is `1`,
there is an edge-scalar family `s : Edge G → ℂˣ` whose oriented incidence product
at every vertex `v` equals `t v`.

This is the spanning-tree coboundary step of the absorption argument in the
Fundamental Theorem for injective PEPS (arXiv:1804.04964, Section 3), recorded in
`docs/paper-gaps/peps_gaugeConsistency_connectivity_gap.tex`. Together with
`prod_orientedIncidence_eq_one` it shows that, on a connected graph, the
product-one condition is exactly the solvability criterion. -/
theorem exists_edgeScalars_of_connected (hconn : G.Connected)
    (t : V → ℂˣ) (ht : (∏ v, t v) = 1) :
    ∃ s : Edge G → ℂˣ, ∀ v : V, orientedIncidence (G := G) s v = t v := by
  let H : Subgroup (V → ℂˣ) := (MonoidHom.mk' (orientedIncidence (G := G)) fun s s' ↦ by
    funext v
    simp only [orientedIncidence, Pi.mul_apply, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun ie _ ↦ ?_
    by_cases h : ie.val.val.1 = v <;> simp [edgeScalarUnit, h, mul_comm]).range
  have hadj (c : ℂˣ) {u v : V} (h : G.Adj u v) :
      (Pi.mulSingle u c * (Pi.mulSingle v c)⁻¹ : V → ℂˣ) ∈ H := by
    rcases h.ne.lt_or_gt with huv | hvu
    · exact ⟨Pi.mulSingle ⟨(u, v), huv, h⟩ c, orientedIncidence_mulSingle _ c⟩
    · have := H.inv_mem ⟨Pi.mulSingle ⟨(v, u), hvu, h.symm⟩ c, orientedIncidence_mulSingle _ c⟩
      simpa using this
  have hwalk (c : ℂˣ) {u v : V} (p : G.Walk u v) :
      (Pi.mulSingle u c * (Pi.mulSingle v c)⁻¹ : V → ℂˣ) ∈ H := by
    induction p with
    | nil => simp
    | cons h _ ih => simpa [mul_assoc] using H.mul_mem (hadj c h) ih
  obtain ⟨r⟩ := hconn.nonempty
  have hr : ∏ v, (Pi.mulSingle r (t v) : V → ℂˣ) = 1 :=
    (map_prod (MonoidHom.mulSingle (fun _ : V ↦ ℂˣ) r) t Finset.univ).symm.trans
      (by rw [ht, map_one])
  have hmem : t ∈ H := by
    have h : ∏ v, (Pi.mulSingle v (t v) * (Pi.mulSingle r (t v))⁻¹) ∈ H :=
      H.prod_mem fun v _ ↦ hwalk (t v) (hconn.preconnected v r).some
    rwa [Finset.prod_mul_distrib, Finset.prod_inv_distrib, hr, inv_one, mul_one,
      Finset.univ_prod_mulSingle] at h
  obtain ⟨s, hs⟩ := hmem
  exact ⟨s, congrFun hs⟩

end PEPS
end TNLean
