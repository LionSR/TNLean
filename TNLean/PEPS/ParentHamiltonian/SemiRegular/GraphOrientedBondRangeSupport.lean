/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.ParentHamiltonian.SemiRegular.GraphOrientedAveragingBondState
import TNLean.PEPS.Injectivity.Multiplicity.PhysicalProductRangeSupport
import TNLean.PEPS.Injectivity.Multiplicity.CoherentMultiplicityTransport
import TNLean.PEPS.ParentHamiltonian.Region.RegionPhysicalGroundSpaceTransport

/-!
# Canonical parent bond support for arbitrary edge orientations

The actual open-region internal factors are weighted relative representation
matrices. Reversing a native edge reverses the relative group element and
transposes its ordered physical endpoint pair. Support for both single-bond
matrix orders therefore gives support for every actual internal slice, with
all crossing factors retained. Edge-covering canonical parent constraints then
imply the full physical product range without a ground-space equality hypothesis.

Source: SCP10, arXiv:1001.3807, regional contraction and Section 7,
lines 2977–3019.
-/

@[expose] public section

open ManyBody (Edge)

noncomputable section
open scoped Matrix BigOperators
namespace TNLean.PEPS
variable {V : Type*} [Fintype V] [LinearOrder V]
variable {Γ : SimpleGraph V} [DecidableRel Γ.Adj]

section InternalBondSlices

omit [Fintype V] [DecidableRel Γ.Adj] in
/-- Fix the retained physical crossing endpoints and regroup all internal
physical endpoints into head-tail pairs. -/
def graphRegionInternalBondSlice {X : Type*} (R : Finset V) (σ : RegionBoundaryEdge Γ R → X) :
    (RegionHalfEdgeConfig (Γ := Γ) X R → ℂ) →ₗ[ℂ]
      ((RegionInternalEdge Γ R → X × X) → ℂ) where
  toFun ψ β := ψ ((regionHalfEdgeLabelEquiv R).symm
    (σ, (fun e => (β e).2), fun e => (β e).1))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype V] [DecidableRel Γ.Adj] in
/-- The same internal-bond slice in the numbered physical coordinates of the
actual regional parent construction. -/
def regionInternalBondSlice {X : Type*} {p : ℕ}
    (e : (v : V) → (IncidentEdge Γ v → X) ≃ Fin p)
    (R : Finset V) (σ : RegionBoundaryEdge Γ R → X) :
    (RegionPhysicalConfig (d := p) R → ℂ) →ₗ[ℂ]
      ((RegionInternalEdge Γ R → X × X) → ℂ) where
  toFun ψ β := ψ (fun v => e v.val ((regionHalfEdgeLabelEquiv R).symm
    (σ, (fun f => (β f).2), fun f => (β f).1) v))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Numbered open-region columns and native incidence columns have identical
internal slices under the actual physical enumerations. -/
theorem regionInternalBondSlice_openRegionWeight {X : Type*} [Fintype X] {p : ℕ}
    (a : (v : V) → (IncidentEdge Γ v → X) → (IncidentEdge Γ v → X) → ℂ)
    (e : (v : V) → (IncidentEdge Γ v → X) ≃ Fin p)
    (R : Finset V) (θ σ : RegionBoundaryEdge Γ R → X) :
    regionInternalBondSlice e R σ
      (openRegionWeight (groupBondTensor (fun v η s => a v η ((e v).symm s)))
        R (fun f => Fintype.equivFin X (θ f))) =
      graphRegionInternalBondSlice R σ (graphOpenRegionNetwork a R θ) := by
  funext β
  change openRegionWeight _ R _ _ = graphOpenRegionNetwork a R θ _
  rw [openRegionWeight_groupBondTensor_eq_graphOpenRegionNetwork]
  simp only [graphOpenRegionNetwork, Equiv.symm_apply_apply]

omit [Fintype V] [DecidableRel Γ.Adj] in
private theorem regionHalfEdgeLabelEquiv_global_update {X : Type*}
    (R : Finset V) (β : Edge Γ → X × X) (f : RegionInternalEdge Γ R) (s : X × X) :
    regionHalfEdgeLabelEquiv R
      (fun v => graphSiteBondEndpointEquiv.symm (Function.update β f.val s) v.val) =
      ((regionHalfEdgeLabelEquiv R
          (fun v => graphSiteBondEndpointEquiv.symm β v.val)).1,
        (fun g => (Function.update (fun g : RegionInternalEdge Γ R => β g.val) f s g).2),
        fun g => (Function.update (fun g : RegionInternalEdge Γ R => β g.val) f s g).1) := by
  classical
  have hupdate (g : RegionInternalEdge Γ R) :
      Function.update β f.val s g.val =
        Function.update (fun g : RegionInternalEdge Γ R => β g.val) f s g := by
    by_cases h : g = f
    · subst g
      simp only [Function.update_self]
    · rw [Function.update_of_ne h, Function.update_of_ne (Subtype.coe_ne_coe.mpr h)]
  apply Prod.ext
  · funext g
    have hne : g.val ≠ f.val := by
      intro h
      have hg : ManyBody.IsRegionBoundaryEdge R f.val := h ▸ g.property
      rcases hg with ht | hh
      · exact ht.2 f.property.2
      · exact hh.1 f.property.1
    by_cases ht : g.val.val.1 ∈ R
    · simp only [regionHalfEdgeLabelEquiv_apply_boundary_tail R _ g ht,
        graphSiteBondEndpointEquiv_symm_tail, Function.update_of_ne hne]
    · have hh : g.val.val.2 ∈ R := (g.property.resolve_left (fun h => ht h.1)).2
      simp only [regionHalfEdgeLabelEquiv_apply_boundary_head R _ g hh,
        graphSiteBondEndpointEquiv_symm_head, Function.update_of_ne hne]
  · apply Prod.ext <;> funext g
    · simp only [regionHalfEdgeLabelEquiv_apply_internal_tail,
        graphSiteBondEndpointEquiv_symm_tail, hupdate]
    · simp only [regionHalfEdgeLabelEquiv_apply_internal_head,
        graphSiteBondEndpointEquiv_symm_head, hupdate]

omit [Fintype V] [DecidableRel Γ.Adj] in
private theorem graphSiteBondEndpointEquiv_update_outside {X : Type*}
    (R : Finset V) (β : Edge Γ → X × X) (f : RegionInternalEdge Γ R) (s : X × X)
    (v : V) (hv : v ∉ R) :
    graphSiteBondEndpointEquiv.symm (Function.update β f.val s) v =
      graphSiteBondEndpointEquiv.symm β v := by
  classical
  funext g
  have hne : g.val ≠ f.val := by
    intro h
    have hg : f.val.val.1 = v ∨ f.val.val.2 = v := h ▸ g.property
    rcases hg with ht | hh
    · exact hv (ht ▸ f.property.1)
    · exact hv (hh ▸ f.property.2)
  simp only [graphSiteBondEndpointEquiv, Equiv.coe_fn_symm_mk,
    Function.update_of_ne hne]

omit [DecidableRel Γ.Adj] in
/-- An internal one-bond slice of a regional slice is the same one-bond slice
of the global vector, after the actual incidence regrouping. -/
theorem regionInternalBondSlice_regionSliceMap_update {X : Type*} {p : ℕ}
    (e : (v : V) → (IncidentEdge Γ v → X) ≃ Fin p)
    (R : Finset V) (β : Edge Γ → X × X) (f : RegionInternalEdge Γ R)
    (ψ : (V → Fin p) → ℂ) (s : X × X) :
    regionInternalBondSlice e R
        (regionHalfEdgeLabelEquiv R
          (fun v => graphSiteBondEndpointEquiv.symm β v.val)).1
        (regionSliceMap R (fun v => e v.val (graphSiteBondEndpointEquiv.symm β v.val)) ψ)
        (Function.update (fun g : RegionInternalEdge Γ R => β g.val) f s) =
      ψ (fun v => e v (graphSiteBondEndpointEquiv.symm (Function.update β f.val s) v)) := by
  classical
  have hreg := congrArg (regionHalfEdgeLabelEquiv (Γ := Γ) R).symm
    (regionHalfEdgeLabelEquiv_global_update R β f s)
  simp only [Equiv.symm_apply_apply] at hreg
  change ψ (assembleRegionσ R _ _) = _
  congr 1
  funext v
  by_cases hv : v ∈ R
  · simp only [assembleRegionσ, hv, dite_true]
    rw [← hreg]
  · simp only [assembleRegionσ, hv, dite_false]
    rw [graphSiteBondEndpointEquiv_update_outside R β f s v hv]

/-- Edge-covering actual parent constraints force the full product range
whenever every actual regional internal slice lies in the corresponding
internal product range. This statement imposes no rank condition on the map. -/
theorem regionParentGroundSpace_mem_product_range_of_internal_slices
    {X In : Type*} [Finite X] [Fintype In] {p : ℕ}
    (A : Tensor Γ p) (e : (v : V) → (IncidentEdge Γ v → X) ≃ Fin p)
    (F : Matrix (X × X) In ℂ) {ι : Type*} (R : ι → Finset V)
    (hcover : ∀ f : Edge Γ, ∃ i, f.val.1 ∈ R i ∧ f.val.2 ∈ R i)
    (hsupport : ∀ i σ (φ : RegionPhysicalConfig (d := p) (R i) → ℂ),
      φ ∈ regionGroundSpace A (R i) →
        regionInternalBondSlice e (R i) σ φ ∈
          LinearMap.range (physicalProductMap (RegionInternalEdge Γ (R i)) F))
    {ψ : (V → Fin p) → ℂ} (hψ : ψ ∈ regionParentGroundSpace A R) :
    (fun β => ψ (fun v => e v (graphSiteBondEndpointEquiv.symm β v))) ∈
      LinearMap.range (physicalProductMap (Edge Γ) F) := by
  classical
  apply (mem_range_physicalProductMap_iff F _).mpr
  intro f β
  obtain ⟨i, ht, hh⟩ := hcover f
  let fR : RegionInternalEdge Γ (R i) := ⟨f, ht, hh⟩
  have hlocal := (mem_regionParentGroundSpace_iff A R ψ).mp hψ i
    (fun v => e v.val (graphSiteBondEndpointEquiv.symm β v.val))
  have hs := hsupport i (regionHalfEdgeLabelEquiv (R i)
    (fun v => graphSiteBondEndpointEquiv.symm β v.val)).1 _ hlocal
  have hone := (mem_range_physicalProductMap_iff F _).mp hs fR
    (fun g : RegionInternalEdge Γ (R i) => β g.val)
  simpa only [regionInternalBondSlice_regionSliceMap_update, fR] using hone

end InternalBondSlices

variable {G X Z : Type*} [Group G] [Fintype G] [Fintype X] [DecidableEq X] [Fintype Z]

omit [Fintype V] [DecidableRel Γ.Adj] [Fintype G] in
/-- A native internal factor has the prescribed single-bond support in
both possible orientations. Source: SCP10, Section 7, lines 2977–3019. -/
theorem graphOrientedOpenInternalFactor_mem_range_of_factors
    (U : G →* Matrix X X ℂ) (W : Matrix X X ℂ) (o : Edge Γ → Bool)
    (F : Matrix (X × X) Z ℂ)
    (hF : ∀ g, (fun r : X × X => (W ^ 2 * U g) r.1 r.2) ∈ (Matrix.mulVecLin F).range)
    (hFt : ∀ g, (fun r : X × X => (W ^ 2 * U g) r.2 r.1) ∈ (Matrix.mulVecLin F).range)
    (R : Finset V) (q : RegionVertex R → G) (f : RegionInternalEdge Γ R) :
    graphOrientedOpenInternalFactor U W o R q f ∈ (Matrix.mulVecLin F).range := by
  unfold graphOrientedOpenInternalFactor
  cases ho : o f.val
  · simpa only [graphOrientedOpenInternalFactor, ho, Bool.false_eq_true, ↓reduceIte] using
      hF (q ⟨f.val.val.2, f.property.2⟩ * (q ⟨f.val.val.1, f.property.1⟩)⁻¹)
  · simpa only [graphOrientedOpenInternalFactor, ho, ↓reduceIte] using
      hFt (q ⟨f.val.val.1, f.property.1⟩ * (q ⟨f.val.val.2, f.property.2⟩)⁻¹)

/-- Fixing the physical crossing endpoints in the actual oriented open
contraction leaves the coherent product of its derived internal factors.
Source: SCP10, Section 7, lines 2977–3019. -/
theorem graphRegionInternalBondSlice_orientedAveragingSite
    (U : G →* Matrix X X ℂ) (W : Matrix X X ℂ) (hc : ∀ g, Commute W (U g))
    (o : Edge Γ → Bool) (R : Finset V) (θ σ : RegionBoundaryEdge Γ R → X) :
    graphRegionInternalBondSlice R σ
      (graphOpenRegionNetwork (graphOrientedAveragingSite U W o) R θ) =
      fun β => ∑ q : RegionVertex R → G, (Fintype.card G : ℂ)⁻¹ ^ R.card *
        (∏ f : RegionBoundaryEdge Γ R, graphOrientedOpenBoundaryFactor U W o R q f (θ f) (σ f)) *
        ∏ f : RegionInternalEdge Γ R, graphOrientedOpenInternalFactor U W o R q f (β f) := by
  funext β
  change graphOpenRegionNetwork (graphOrientedAveragingSite U W o) R θ
    ((regionHalfEdgeLabelEquiv R).symm
      (σ, (fun f => (β f).2), fun f => (β f).1)) = _
  rw [graphOpenBondRegrouping_orientedAveragingSite U W hc o R θ (σ, β),
    graphOrientedOpenBondCoordinates_eq_sum_prod]

/-- Every actual oriented open contraction inherits internal product support
from both matrix orders of its weighted relative representation factors, for
arbitrary retained virtual and physical crossing labels. -/
theorem graphRegionInternalBondSlice_mem_range_of_oriented_factors
    (U : G →* Matrix X X ℂ) (W : Matrix X X ℂ) (hc : ∀ g, Commute W (U g))
    (o : Edge Γ → Bool) (F : Matrix (X × X) Z ℂ)
    (hF : ∀ g, (fun r : X × X => (W ^ 2 * U g) r.1 r.2) ∈ (Matrix.mulVecLin F).range)
    (hFt : ∀ g, (fun r : X × X => (W ^ 2 * U g) r.2 r.1) ∈ (Matrix.mulVecLin F).range)
    (R : Finset V) (θ σ : RegionBoundaryEdge Γ R → X) :
    graphRegionInternalBondSlice R σ
      (graphOpenRegionNetwork (graphOrientedAveragingSite U W o) R θ) ∈
        LinearMap.range (physicalProductMap (RegionInternalEdge Γ R) F) := by
  classical
  have hf : ∀ (q : RegionVertex R → G) (f : RegionInternalEdge Γ R),
      ∃ x, Matrix.mulVecLin F x = graphOrientedOpenInternalFactor U W o R q f := by
    intro q f
    exact graphOrientedOpenInternalFactor_mem_range_of_factors U W o F hF hFt R q f
  choose x hx using hf
  rw [graphRegionInternalBondSlice_orientedAveragingSite U W hc]
  let c (q : RegionVertex R → G) : ℂ := (Fintype.card G : ℂ)⁻¹ ^ R.card *
    ∏ f : RegionBoundaryEdge Γ R, graphOrientedOpenBoundaryFactor U W o R q f (θ f) (σ f)
  refine ⟨fun β => ∑ q : RegionVertex R → G, c q * ∏ f, x q f (β f), ?_⟩
  exact physicalProductMap_sum_prod_eq F c (fun f q => x q f)
    (fun f q => graphOrientedOpenInternalFactor U W o R q f) (fun f q => hx q f)

/-- Every vector in the genuine oriented regional PEPS range has the
prescribed internal product support, derived from every open boundary column. -/
theorem regionInternalBondSlice_mem_range_of_oriented_factors {p : ℕ}
    (U : G →* Matrix X X ℂ) (W : Matrix X X ℂ) (hc : ∀ g, Commute W (U g))
    (o : Edge Γ → Bool) (F : Matrix (X × X) Z ℂ)
    (hF : ∀ g, (fun r : X × X => (W ^ 2 * U g) r.1 r.2) ∈ (Matrix.mulVecLin F).range)
    (hFt : ∀ g, (fun r : X × X => (W ^ 2 * U g) r.2 r.1) ∈ (Matrix.mulVecLin F).range)
    (e : (v : V) → (IncidentEdge Γ v → X) ≃ Fin p)
    (R : Finset V) (σ : RegionBoundaryEdge Γ R → X)
    {ψ : RegionPhysicalConfig (d := p) R → ℂ}
    (hψ : ψ ∈ regionGroundSpace (numberedGraphOrientedAveragingTensor U W o e) R) :
    regionInternalBondSlice e R σ ψ ∈ LinearMap.range
      (physicalProductMap (RegionInternalEdge Γ R) F) := by
  classical
  let A := numberedGraphOrientedAveragingTensor U W o e
  let S := LinearMap.range (physicalProductMap (RegionInternalEdge Γ R) F)
  have hle : regionGroundSpace A R ≤ S.comap (regionInternalBondSlice e R σ) := by
    apply (regionGroundSpace_le_iff A R _).mpr
    intro μ
    let θ : RegionBoundaryEdge Γ R → X := fun f => (Fintype.equivFin X).symm (μ f)
    have hμ : (fun f => Fintype.equivFin X (θ f)) = μ := by
      funext f
      exact Equiv.apply_symm_apply _ _
    change regionInternalBondSlice e R σ (openRegionWeight A R μ) ∈ S
    rw [← hμ]
    change regionInternalBondSlice e R σ
      (openRegionWeight (groupBondTensor
        (fun v η s => graphOrientedAveragingSite U W o v η ((e v).symm s)))
        R (fun f => Fintype.equivFin X (θ f))) ∈ S
    rw [regionInternalBondSlice_openRegionWeight]
    exact graphRegionInternalBondSlice_mem_range_of_oriented_factors U W hc o F hF hFt R θ σ
  exact hle hψ

/-- Support for the actual oriented single-bond factors and edge-covering
canonical parent constraints give full physical product support for every
parent ground vector. Source: SCP10, Theorem 5.7 and Section 7, lines 2977–3019. -/
theorem regionParentGroundSpace_mem_product_range_of_oriented_factors {p : ℕ}
    (U : G →* Matrix X X ℂ) (W : Matrix X X ℂ) (hc : ∀ g, Commute W (U g))
    (o : Edge Γ → Bool) (F : Matrix (X × X) Z ℂ)
    (hF : ∀ g, (fun r : X × X => (W ^ 2 * U g) r.1 r.2) ∈ (Matrix.mulVecLin F).range)
    (hFt : ∀ g, (fun r : X × X => (W ^ 2 * U g) r.2 r.1) ∈ (Matrix.mulVecLin F).range)
    (e : (v : V) → (IncidentEdge Γ v → X) ≃ Fin p)
    {ι : Type*} (R : ι → Finset V)
    (hcover : ∀ f : Edge Γ, ∃ i, f.val.1 ∈ R i ∧ f.val.2 ∈ R i)
    {ψ : (V → Fin p) → ℂ}
    (hψ : ψ ∈ regionParentGroundSpace (numberedGraphOrientedAveragingTensor U W o e) R) :
    (fun β => ψ (fun v => e v (graphSiteBondEndpointEquiv.symm β v))) ∈
      LinearMap.range (physicalProductMap (Edge Γ) F) :=
  regionParentGroundSpace_mem_product_range_of_internal_slices _ e F R hcover
    (fun i σ _φ hφ => regionInternalBondSlice_mem_range_of_oriented_factors
      U W hc o F hF hFt e (R i) σ hφ) hψ

end TNLean.PEPS
