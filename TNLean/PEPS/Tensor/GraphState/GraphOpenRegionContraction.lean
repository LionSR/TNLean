/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Graph.Region.RegionBonds
public import TNLean.PEPS.Tensor.GraphState.RegularOpenRegion

/-!
# Actual open graph coefficients with dependent physical alphabets

The native incident-edge labels split into internal labels and prescribed crossing
labels. Summing the actual contraction over incident assignments with this boundary
condition therefore sums each internal assignment exactly once. The physical
alphabet may depend on the vertex. For a uniform numbered physical alphabet the
coefficients are exactly the existing open-region coefficients of the same site
family, with the virtual alphabet enumerated into finite indices.

Source: SCP10, arXiv:1001.3807, regional contraction algebra, lines 1765–1920
and 1935–1957, and Section 7, lines 2977–3019. These are finite-simple-graph
contraction identities. No boundary-state equivalence, Gram identity, energy,
or parent-Hamiltonian membership statement is asserted.
-/

@[expose] public section

open ManyBody (Edge)

noncomputable section
open scoped BigOperators Matrix
namespace TNLean.PEPS
variable {V : Type*} [Fintype V] [LinearOrder V]
variable {Γ : SimpleGraph V} [DecidableRel Γ.Adj]
variable {X : Type*} [Fintype X]

/-- The bonds that touch a region are its internal bonds and its boundary bonds. -/
def incidentSplit (R : Finset V) : RegionIncidentEdge Γ R ≃ RegionInternalEdge Γ R ⊕
    RegionBoundaryEdge Γ R where
  toFun e := if h : e.val.val.1 ∈ R ∧ e.val.val.2 ∈ R then .inl ⟨e.val, h⟩ else
    .inr ⟨e.val, ManyBody.IsRegionIncidentEdge.isRegionBoundaryEdge e.property h⟩
  invFun
    | .inl e => ⟨e.val, Or.inl e.property.1⟩
    | .inr e => ⟨e.val, ManyBody.isRegionBoundaryEdge_touches R e.property⟩
  left_inv e := by
    dsimp only
    split_ifs <;> rfl
  right_inv e := by
    rcases e with e | e
    · simp [e.property]
    · have hn : ¬ (e.val.val.1 ∈ R ∧ e.val.val.2 ∈ R) := by
        rcases e.property with ht | hh
        · exact fun h => ht.2 h.2
        · exact fun h => hh.1 h.1
      simp [hn]

/-- The native incident virtual labels split into internal and crossing labels.
Source: SCP10, lines 1765–1920 and 1935–1957, and Section 7, lines 2977–3019. -/
def graphRegionIncidentConfigEquiv (R : Finset V) :
    (RegionIncidentEdge Γ R → X) ≃ (RegionInternalEdge Γ R → X) × (RegionBoundaryEdge Γ R → X) :=
  ((incidentSplit R).arrowCongr (Equiv.refl X)).trans
    (Equiv.sumArrowEquivProdArrow _ _ X)

open scoped Classical in
/-- The actual open-region coefficient with a vertex-dependent physical alphabet.
Source: SCP10, lines 1765–1920 and 1935–1957, and Section 7, lines 2977–3019. -/
def graphOpenRegionNetwork {P : V → Type*}
    (a : (v : V) → (IncidentEdge Γ v → X) → P v → ℂ) (R : Finset V)
    (θ : RegionBoundaryEdge Γ R → X) (σ : (v : RegionVertex R) → P v.val) : ℂ :=
  ∑ η : RegionIncidentEdge Γ R → X,
    if (fun e : RegionBoundaryEdge Γ R => η ⟨e.val, ManyBody.isRegionBoundaryEdge_touches R
      e.property⟩) =
      θ then
      ∏ v : RegionVertex R, a v.val (fun e => η ⟨e.val, isRegionIncidentEdge_of_regionVertex R v e⟩)
        (σ v)
    else 0

omit [Fintype V] [DecidableRel Γ.Adj] [Fintype X] in
/-- The internal factor reads the same native incident-edge label.
Source: SCP10, lines 1765–1920 and 1935–1957, and Section 7, lines 2977–3019. -/
@[simp] theorem graphRegionIncidentConfigEquiv_apply_internal (R : Finset V)
    (η : RegionIncidentEdge Γ R → X) (e : RegionInternalEdge Γ R) :
    (graphRegionIncidentConfigEquiv R η).1 e = η ⟨e.val, Or.inl e.property.1⟩ := rfl

omit [Fintype V] [DecidableRel Γ.Adj] [Fintype X] in
/-- The boundary factor reads the same native crossing-edge label.
Source: SCP10, lines 1765–1920 and 1935–1957, and Section 7, lines 2977–3019. -/
@[simp] theorem graphRegionIncidentConfigEquiv_apply_boundary (R : Finset V)
    (η : RegionIncidentEdge Γ R → X) (e : RegionBoundaryEdge Γ R) :
    (graphRegionIncidentConfigEquiv R η).2 e =
      η ⟨e.val, ManyBody.isRegionBoundaryEdge_touches R e.property⟩ := rfl

/-- Fixing the crossing labels leaves exactly one sum over internal bond labels.
Source: SCP10, lines 1765–1920 and 1935–1957, and Section 7, lines 2977–3019. -/
theorem graphOpenRegionNetwork_eq_sum_internal {P : V → Type*}
    (a : (v : V) → (IncidentEdge Γ v → X) → P v → ℂ) (R : Finset V)
    (θ : RegionBoundaryEdge Γ R → X) (σ : (v : RegionVertex R) → P v.val) :
    graphOpenRegionNetwork a R θ σ =
      ∑ ξ : RegionInternalEdge Γ R → X, ∏ v : RegionVertex R,
        a v.val (fun e => (graphRegionIncidentConfigEquiv R).symm (ξ, θ)
          ⟨e.val, isRegionIncidentEdge_of_regionVertex R v e⟩) (σ v) := by
  classical
  unfold graphOpenRegionNetwork
  rw [← (graphRegionIncidentConfigEquiv (X := X) R).symm.sum_comp, Fintype.sum_prod_type]
  have hb (ξ : RegionInternalEdge Γ R → X) (ζ : RegionBoundaryEdge Γ R → X) :
      (fun e : RegionBoundaryEdge Γ R => (graphRegionIncidentConfigEquiv R).symm (ξ, ζ)
        ⟨e.val, ManyBody.isRegionBoundaryEdge_touches R e.property⟩) = ζ := by
    funext e
    rw [← graphRegionIncidentConfigEquiv_apply_boundary R
      ((graphRegionIncidentConfigEquiv R).symm (ξ, ζ)) e, Equiv.apply_symm_apply]
  simp_rw [hb]
  simp

/-- Numbering the virtual alphabet gives the existing actual open-region coefficient.
Source: SCP10, lines 1765–1920 and 1935–1957, and Section 7, lines 2977–3019. -/
theorem openRegionWeight_groupBondTensor_eq_graphOpenRegionNetwork {d : ℕ}
    (a : (v : V) → (IncidentEdge Γ v → X) → Fin d → ℂ)
    (R : Finset V) (θ : RegionBoundaryEdge Γ R → X) (σ : RegionPhysicalConfig (d := d) R) :
    openRegionWeight (groupBondTensor a) R (fun e => Fintype.equivFin X (θ e)) σ =
      graphOpenRegionNetwork a R θ σ := by
  classical
  let E : (RegionIncidentEdge Γ R → X) ≃ RegionIncidentConfig (groupBondTensor a) R :=
    Equiv.piCongrRight fun _ => Fintype.equivFin X
  rw [openRegionWeight, ← E.sum_comp]
  unfold graphOpenRegionNetwork
  apply Finset.sum_congr rfl
  intro η _
  have hlabel : regionIncidentBoundaryLabel (groupBondTensor a) R (E η) =
      (fun e => Fintype.equivFin X (θ e)) ↔
      (fun e : RegionBoundaryEdge Γ R => η ⟨e.val, ManyBody.isRegionBoundaryEdge_touches R
        e.property⟩) =
        θ :=
    (Equiv.piCongrRight (fun _ : RegionBoundaryEdge Γ R => Fintype.equivFin X)).injective.eq_iff
  simp only [hlabel]
  split_ifs
  · simp only [regionIncidentWeight, groupBondTensor, E, Equiv.piCongrRight_apply,
      Pi.map_apply, Equiv.symm_apply_apply]
  · rfl
end TNLean.PEPS
