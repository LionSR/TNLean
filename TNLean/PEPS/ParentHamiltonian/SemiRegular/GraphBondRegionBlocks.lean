/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Graph.Holonomy.RegularRegionCoordinates
public import TNLean.PEPS.Injectivity.Multiplicity.SemiRegularBoundaryTransport
public import TNLean.PEPS.ParentHamiltonian.GInjective.MixedPhysicalProductMap
public import TNLean.PEPS.ParentHamiltonian.Region.RegionOperatorBlocks

/-!
# Regional blocks of the actual graph bond transformation

The product of bond maps, in the numbered physical coordinates of the graph,
has regional blocks that factor into exterior scalars, one-ended crossing
maps, and full internal maps. For multiplicity restoration, the crossing maps
are scalar multiples of the boundary filters. All these statements follow
from the coefficients of the global operator.

Source: SCP10, arXiv:1001.3807, Section 7, lines 2977–3019.
-/

@[expose] public section

open ManyBody (Edge)

noncomputable section
open scoped BigOperators Matrix
namespace TNLean.PEPS

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {Γ : SimpleGraph V} [DecidableRel Γ.Adj]
variable {X Y : Type*} {p q : ℕ}

/-- The global product of actual head-tail bond maps, one for each edge, in numbered
physical coordinates. Source: SCP10, Section 7, lines 2977–3019. -/
def graphNumberedBondFamilyMatrix
    (eX : (v : V) → (IncidentEdge Γ v → X) ≃ Fin p)
    (eY : (v : V) → (IncidentEdge Γ v → Y) ≃ Fin q)
    (F : Edge Γ → Matrix (Y × Y) (X × X) ℂ) : Matrix (V → Fin q) (V → Fin p) ℂ :=
  fun τ σ => ∏ f : Edge Γ,
    F f ((eY f.val.2).symm (τ f.val.2) (edgeRightIncident f),
        (eY f.val.1).symm (τ f.val.1) (edgeLeftIncident f))
      ((eX f.val.2).symm (σ f.val.2) (edgeRightIncident f),
        (eX f.val.1).symm (σ f.val.1) (edgeLeftIncident f))

/-- The global product of one head-tail bond map, in numbered physical
coordinates. Source: SCP10, Section 7, lines 2977–3019. -/
abbrev graphNumberedBondMatrix
    (eX : (v : V) → (IncidentEdge Γ v → X) ≃ Fin p)
    (eY : (v : V) → (IncidentEdge Γ v → Y) ≃ Fin q)
    (F : Matrix (Y × Y) (X × X) ℂ) : Matrix (V → Fin q) (V → Fin p) ℂ :=
  graphNumberedBondFamilyMatrix eX eY fun _ => F

/-- Regroup numbered regional configurations into crossing endpoints and
internal head-tail pairs. Source: SCP10, Section 7, lines 2977–3019. -/
def regionBondConfigEquiv
    (e : (v : V) → (IncidentEdge Γ v → X) ≃ Fin p) (R : Finset V) :
    RegionPhysicalConfig (d := p) R ≃
      (RegionBoundaryEdge Γ R → X) × (RegionInternalEdge Γ R → X × X) :=
  (Equiv.piCongrRight fun v : {v // v ∈ R} => (e v.val).symm).trans
    ((regionHalfEdgeLabelEquiv R).trans {
      toFun := fun β => (β.1, fun f => (β.2.2 f, β.2.1 f))
      invFun := fun β => (β.1, (fun f => (β.2 f).2), fun f => (β.2 f).1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl })

/-- The fixed physical endpoint outside a crossing bond. -/
def regionOutsideBoundaryEndpoint
    (e : (v : V) → (IncidentEdge Γ v → X) ≃ Fin p) (R : Finset V)
    (σ : RegionPhysicalConfig (d := p) (Finset.univ \ R)) (f : RegionBoundaryEdge Γ R) : X :=
  if ht : f.val.val.1 ∈ R then
    (e f.val.val.2).symm (σ ⟨f.val.val.2, Finset.mem_sdiff.mpr
      ⟨Finset.mem_univ _, (f.property.resolve_right (fun h => h.1 ht)).2⟩⟩)
      (edgeRightIncident f.val)
  else (e f.val.val.1).symm (σ ⟨f.val.val.1, Finset.mem_sdiff.mpr
    ⟨Finset.mem_univ _, ht⟩⟩) (edgeLeftIncident f.val)

/-- Fixing the exterior endpoints of a bond leaves a matrix on its inside
endpoint, with the original head-tail orientation retained. -/
def graphBoundaryBondFamilyMatrix (F : Edge Γ → Matrix (Y × Y) (X × X) ℂ) (R : Finset V)
    (γY : RegionBoundaryEdge Γ R → Y) (γX : RegionBoundaryEdge Γ R → X)
    (f : RegionBoundaryEdge Γ R) : Matrix Y X ℂ :=
  fun y x => if f.val.val.1 ∈ R then F f.val (γY f, y) (γX f, x)
    else F f.val (y, γY f) (x, γX f)

/-- Bonds wholly outside a region contribute this scalar to its operator block. -/
def graphExteriorBondFamilyCoefficient
    (eX : (v : V) → (IncidentEdge Γ v → X) ≃ Fin p)
    (eY : (v : V) → (IncidentEdge Γ v → Y) ≃ Fin q)
    (F : Edge Γ → Matrix (Y × Y) (X × X) ℂ) (R : Finset V)
    (τ : RegionPhysicalConfig (d := q) (Finset.univ \ R))
    (σ : RegionPhysicalConfig (d := p) (Finset.univ \ R)) : ℂ :=
  ∏ f : RegionOutsideEdge Γ R,
    F f.val ((eY f.val.val.2).symm (τ ⟨f.val.val.2, by simp [f.property.2]⟩)
      (edgeRightIncident f.val),
        (eY f.val.val.1).symm (τ ⟨f.val.val.1, by simp [f.property.1]⟩) (edgeLeftIncident f.val))
      ((eX f.val.val.2).symm (σ ⟨f.val.val.2, by simp [f.property.2]⟩) (edgeRightIncident f.val),
        (eX f.val.val.1).symm (σ ⟨f.val.val.1, by simp [f.property.1]⟩) (edgeLeftIncident f.val))

/-- A graph-edge product splits into exterior, crossing, and internal bonds. -/
theorem prod_edge_eq_exterior_boundary_internal (R : Finset V) (w : Edge Γ → ℂ) :
    (∏ f, w f) = (∏ f : RegionOutsideEdge Γ R, w f.val) *
      ((∏ f : RegionBoundaryEdge Γ R, w f.val) * ∏ f : RegionInternalEdge Γ R, w f.val) := by
  classical
  have h (f : Edge Γ) : w f =
      (if _h : f.val.1 ∉ R ∧ f.val.2 ∉ R then w f else 1) *
        ((if _h : ManyBody.IsRegionBoundaryEdge R f then w f else 1) *
          (if _h : f.val.1 ∈ R ∧ f.val.2 ∈ R then w f else 1)) := by
    by_cases ht : f.val.1 ∈ R <;> by_cases hh : f.val.2 ∈ R <;>
      simp [ManyBody.IsRegionBoundaryEdge, ht, hh]
  calc
    _ = ∏ f : Edge Γ,
        (if _h : f.val.1 ∉ R ∧ f.val.2 ∉ R then w f else 1) *
          ((if _h : ManyBody.IsRegionBoundaryEdge R f then w f else 1) *
            (if _h : f.val.1 ∈ R ∧ f.val.2 ∈ R then w f else 1)) :=
      Finset.prod_congr rfl (fun f _ => h f)
    _ = _ := by
      simp only [Finset.prod_mul_distrib]
      simp only [Fintype.prod_dite, Finset.prod_const_one, mul_one]

/-- Every block of the actual global bond product is the exterior scalar
 times the mixed product of its crossing and internal factors.
Source: SCP10, Section 7, lines 2977–3019. -/
theorem regionOperatorBlock_graphNumberedBondFamilyMatrix
    (eX : (v : V) → (IncidentEdge Γ v → X) ≃ Fin p)
    (eY : (v : V) → (IncidentEdge Γ v → Y) ≃ Fin q)
    (F : Edge Γ → Matrix (Y × Y) (X × X) ℂ) (R : Finset V)
    (τ : RegionPhysicalConfig (d := q) (Finset.univ \ R))
    (σ : RegionPhysicalConfig (d := p) (Finset.univ \ R))
    (y : RegionPhysicalConfig (d := q) R) (x : RegionPhysicalConfig (d := p) R) :
    regionOperatorBlock R (graphNumberedBondFamilyMatrix eX eY F) τ σ y x =
      graphExteriorBondFamilyCoefficient eX eY F R τ σ *
        mixedPhysicalProductMatrix
          (graphBoundaryBondFamilyMatrix F R (regionOutsideBoundaryEndpoint eY R τ)
            (regionOutsideBoundaryEndpoint eX R σ)) (fun f : RegionInternalEdge Γ R => F f.val)
          (regionBondConfigEquiv eY R y) (regionBondConfigEquiv eX R x) := by
  classical
  unfold regionOperatorBlock graphNumberedBondFamilyMatrix
  rw [prod_edge_eq_exterior_boundary_internal R]
  unfold graphExteriorBondFamilyCoefficient mixedPhysicalProductMatrix
  congr 1
  · apply Finset.prod_congr rfl
    intro f _
    simp only [assembleRegionσ, f.property.1, f.property.2, dite_false]
  · congr 1
    · apply Finset.prod_congr rfl
      intro f _
      by_cases ht : f.val.val.1 ∈ R
      · have hh : f.val.val.2 ∉ R := (f.property.resolve_right (fun h => h.1 ht)).2
        simp only [graphBoundaryBondFamilyMatrix, ht, ite_true, regionOutsideBoundaryEndpoint,
          dite_true, regionBondConfigEquiv, Equiv.trans_apply,
          Equiv.piCongrRight_apply, Pi.map_apply,
          Equiv.coe_fn_mk, regionHalfEdgeLabelEquiv_apply_boundary_tail R _ f ht,
          assembleRegionσ, hh, dite_false]
      · have hh : f.val.val.2 ∈ R := (f.property.resolve_left (fun h => ht h.1)).2
        simp only [graphBoundaryBondFamilyMatrix, ht, ite_false, regionOutsideBoundaryEndpoint,
          dite_false, regionBondConfigEquiv, Equiv.trans_apply,
          Equiv.piCongrRight_apply, Pi.map_apply,
          Equiv.coe_fn_mk, regionHalfEdgeLabelEquiv_apply_boundary_head R _ f hh,
          assembleRegionσ, hh, dite_true]
    · apply Finset.prod_congr rfl
      intro f _
      simp only [regionBondConfigEquiv, Equiv.trans_apply,
          Equiv.piCongrRight_apply, Pi.map_apply,
        Equiv.coe_fn_mk, regionHalfEdgeLabelEquiv_apply_internal_head,
        regionHalfEdgeLabelEquiv_apply_internal_tail, assembleRegionσ, f.property.1, f.property.2,
        dite_true]

/-- The adjoint reverses each actual bond map. -/
@[simp]
theorem graphNumberedBondFamilyMatrix_conjTranspose
    (eX : (v : V) → (IncidentEdge Γ v → X) ≃ Fin p)
    (eY : (v : V) → (IncidentEdge Γ v → Y) ≃ Fin q)
    (F : Edge Γ → Matrix (Y × Y) (X × X) ℂ) :
    (graphNumberedBondFamilyMatrix eX eY F).conjTranspose =
      graphNumberedBondFamilyMatrix eY eX (fun f => (F f).conjTranspose) := by
  ext σ τ
  simp only [graphNumberedBondFamilyMatrix, Matrix.conjTranspose_apply, star_prod]

/-- The adjoint reverses a single bond map applied on every edge. -/
theorem graphNumberedBondMatrix_conjTranspose
    (eX : (v : V) → (IncidentEdge Γ v → X) ≃ Fin p)
    (eY : (v : V) → (IncidentEdge Γ v → Y) ≃ Fin q)
    (F : Matrix (Y × Y) (X × X) ℂ) :
    (graphNumberedBondMatrix eX eY F).conjTranspose =
      graphNumberedBondMatrix eY eX F.conjTranspose :=
  graphNumberedBondFamilyMatrix_conjTranspose eX eY fun _ => F

omit [Fintype V] [DecidableRel Γ.Adj] in
/-- The inverse regional coordinate change assigns the crossing registers
and the tail and head registers to their original site incidences. -/
@[simp]
theorem regionBondConfigEquiv_symm_apply
    (e : (v : V) → (IncidentEdge Γ v → X) ≃ Fin p) (R : Finset V)
    (β : (RegionBoundaryEdge Γ R → X) × (RegionInternalEdge Γ R → X × X)) :
    (regionBondConfigEquiv e R).symm β = fun v => e v.val
      ((regionHalfEdgeLabelEquiv R).symm
        (β.1, (fun f => (β.2 f).2), fun f => (β.2 f).1) v) := rfl

variable {I : Type*} [Fintype I] [DecidableEq I]
variable (ν μ : I → Type*) [∀ i, Fintype (ν i)] [∀ i, DecidableEq (ν i)]
variable [∀ i, Fintype (μ i)] [∀ i, DecidableEq (μ i)]

/-- Fixing the tail of the full supported map gives the boundary filter times
an indicator for the fixed exterior base coordinate. -/
theorem fullMultiplicityBondMap_fixed_tail
    (z y : Σ i, ν i × μ i) (a x : Σ i, ν i) :
    fullMultiplicityBondMap ν μ (y, z) (x, a) =
      (if multiplicityEndpointBase ν μ z = a then (1 : ℂ) else 0) *
        multiplicityBoundaryMap ν μ (fun _ => 1) z y x := by
  rw [fullMultiplicityBondMap_apply]
  by_cases ho : multiplicityEndpointBase ν μ z = a <;>
    by_cases hi : multiplicityEndpointBase ν μ y = x <;>
    simp [Prod.mk.injEq, ho, hi, multiplicityBoundaryMap,
      multiplicityBondAmplitude]

/-- Fixing the head of the supported map gives the same boundary filter;
the equal-multiplicity amplitude is invariant under reversing the bond. -/
theorem fullMultiplicityBondMap_fixed_head
    (z y : Σ i, ν i × μ i) (a x : Σ i, ν i) :
    fullMultiplicityBondMap ν μ (z, y) (a, x) =
      (if multiplicityEndpointBase ν μ z = a then (1 : ℂ) else 0) *
        multiplicityBoundaryMap ν μ (fun _ => 1) z y x := by
  rw [fullMultiplicityBondMap_apply, multiplicityBondAmplitude_comm ν μ z y]
  by_cases ho : multiplicityEndpointBase ν μ z = a <;>
    by_cases hi : multiplicityEndpointBase ν μ y = x <;>
    simp [Prod.mk.injEq, ho, hi, multiplicityBoundaryMap,
      multiplicityBondAmplitude]

omit [Fintype V] [DecidableRel Γ.Adj] in
/-- A crossing factor of the actual global multiplicity map is a scalar
indicator times the one-ended boundary filter, for either orientation. -/
theorem graphBoundaryBondMatrix_fullMultiplicityBondMap (R : Finset V)
    (γY : RegionBoundaryEdge Γ R → Σ i, ν i × μ i)
    (γX : RegionBoundaryEdge Γ R → Σ i, ν i) (f : RegionBoundaryEdge Γ R)
    (y : Σ i, ν i × μ i) (x : Σ i, ν i) :
    graphBoundaryBondFamilyMatrix (fun _ => fullMultiplicityBondMap ν μ) R γY γX f y x =
      (if multiplicityEndpointBase ν μ (γY f) = γX f then (1 : ℂ) else 0) *
        multiplicityBoundaryMap ν μ (fun _ => 1) (γY f) y x := by
  unfold graphBoundaryBondFamilyMatrix
  by_cases ht : f.val.val.1 ∈ R
  · rw [ite_eq_left ht]
    exact fullMultiplicityBondMap_fixed_head ν μ _ _ _ _
  · rw [ite_eq_right ht]
    exact fullMultiplicityBondMap_fixed_tail ν μ _ _ _ _

/-- The fixed exterior contribution of the actual multiplicity map: full
exterior bonds and the exterior base-coordinate indicators on crossing bonds.
Source: SCP10, Section 7, lines 2977–3019. -/
def graphMultiplicityBlockCoefficient
    (eX : (v : V) → (IncidentEdge Γ v → Σ i, ν i) ≃ Fin p)
    (eY : (v : V) → (IncidentEdge Γ v → Σ i, ν i × μ i) ≃ Fin q)
    (R : Finset V)
    (τ : RegionPhysicalConfig (d := q) (Finset.univ \ R))
    (σ : RegionPhysicalConfig (d := p) (Finset.univ \ R)) : ℂ :=
  graphExteriorBondFamilyCoefficient eX eY (fun _ => fullMultiplicityBondMap ν μ) R τ σ *
    ∏ f : RegionBoundaryEdge Γ R,
      if multiplicityEndpointBase ν μ (regionOutsideBoundaryEndpoint eY R τ f) =
          regionOutsideBoundaryEndpoint eX R σ f then 1 else 0

/-- Each block of the actual global supported multiplicity map is a single
scalar times the regional mixed product of boundary filters and internal maps.
The coordinate changes are the genuine incidence regroupings. No regional
range or parent-kernel assumption is used.
Source: SCP10, Section 7, lines 2977–3019. -/
theorem regionOperatorBlock_fullMultiplicityBondMap
    (eX : (v : V) → (IncidentEdge Γ v → Σ i, ν i) ≃ Fin p)
    (eY : (v : V) → (IncidentEdge Γ v → Σ i, ν i × μ i) ≃ Fin q)
    (R : Finset V)
    (τ : RegionPhysicalConfig (d := q) (Finset.univ \ R))
    (σ : RegionPhysicalConfig (d := p) (Finset.univ \ R))
    (y : RegionPhysicalConfig (d := q) R) (x : RegionPhysicalConfig (d := p) R) :
    regionOperatorBlock R
        (graphNumberedBondMatrix eX eY (fullMultiplicityBondMap ν μ)) τ σ y x =
      graphMultiplicityBlockCoefficient ν μ eX eY R τ σ *
        mixedPhysicalProductMatrix
          (fun f : RegionBoundaryEdge Γ R => multiplicityBoundaryMap ν μ (fun _ => 1)
            (regionOutsideBoundaryEndpoint eY R τ f))
          (fun _ : RegionInternalEdge Γ R => fullMultiplicityBondMap ν μ)
          (regionBondConfigEquiv eY R y) (regionBondConfigEquiv eX R x) := by
  rw [regionOperatorBlock_graphNumberedBondFamilyMatrix]
  simp only [mixedPhysicalProductMatrix, graphBoundaryBondMatrix_fullMultiplicityBondMap,
    Finset.prod_mul_distrib, graphMultiplicityBlockCoefficient, mul_assoc]

/-- Reorder numbered regional physical vectors into crossing endpoints and
internal bond pairs. This changes coordinates, not the contraction space. -/
def regionBondPhysicalEquiv {X : Type*} [Fintype X] [DecidableEq X]
    (e : (v : V) → (IncidentEdge Γ v → X) ≃ Fin p) (R : Finset V) :
    (RegionPhysicalConfig (d := p) R → ℂ) ≃ₗ[ℂ]
      (((RegionBoundaryEdge Γ R → X) × (RegionInternalEdge Γ R → X × X)) → ℂ) :=
  LinearEquiv.funCongrLeft ℂ ℂ (regionBondConfigEquiv e R).symm

end TNLean.PEPS
