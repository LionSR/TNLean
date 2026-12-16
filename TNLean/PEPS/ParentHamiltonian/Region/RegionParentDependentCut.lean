/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.PEPS.Tensor.GraphState.GraphDependentCutCoordinates
import TNLean.PEPS.Injectivity.CutSpace.DependentLiftedCutIntersection
import TNLean.PEPS.ParentHamiltonian.Region.RegionParentInteraction

/-!
# Existing regional parent constraints give genuine dependent cut witnesses

For an actual finite-graph PEPS parent, every regional kernel constraint gives
one arbitrary joint boundary on the exposed virtual incidences and the omitted
physical coordinates. When the regions cover the vertices, the independent
local reconstruction theorem turns these witnesses into full-network cut
witnesses for the original tensors.

The parent and its open-region kernel are the existing graph definitions.
No supplied cut membership, spanning statement, or reconstruction assumption
is used. Bond dimensions and site tensors are unrestricted, apart from
nonzero bond dimensions. The existing parent framework uses one physical
alphabet and a simple graph; those scope restrictions remain explicit here.

Source: SCP10, arXiv:1001.3807, the regional parent conditions in Theorem 5.4.
This is the coordinate passage preceding rectangle growth, not the subsequent
microscopic-parent to four-seam intersection theorem.
-/

noncomputable section
open scoped BigOperators
namespace TNLean.PEPS
open DependentBondNetwork TNLean.Network.DependentBondNetwork

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {Γ : SimpleGraph V} [DecidableRel Γ.Adj] {d : ℕ}

/-- The omitted physical coordinates in the cut convention are exactly the
complementary coordinates in the existing graph parent convention. -/
def outsidePhysicalToComplement (R : Finset V)
    (τ : OutsidePhysicalConfig R (fun _ : V ↦ Fin d)) :
    RegionPhysicalConfig (d := d) (Finset.univ \ R) :=
  fun v ↦ τ ⟨v.val, (Finset.mem_sdiff.mp v.property).2⟩

/-- Closing every extra exposed endpoint realizes an ordinary regional
boundary, with arbitrary correlations with the omitted physical coordinates. -/
def graphRegionalCutBoundary (A : Tensor Γ d) (R : Finset V)
    (x : RegionPhysicalConfig (d := d) (Finset.univ \ R) → RegionBoundaryConfig A R → ℂ)
    (p : CutConfig (regionExteriorCut R) (graphBondAlphabet A) ×
      OutsidePhysicalConfig R (fun _ : V ↦ Fin d)) : ℂ :=
  x (outsidePhysicalToComplement R p.2) (regionCutBoundaryLabel A R p.1) *
    cutIdentityWeight (graphBondAlphabet A) (regionExteriorCut R) p.1

/-- The explicit boundary contracts to the actual open-region map, times
only the previously established exterior multiplicity. -/
theorem liftedCutMap_graphRegionalCutBoundary (A : Tensor Γ d) (R : Finset V)
    (x : RegionPhysicalConfig (d := d) (Finset.univ \ R) → RegionBoundaryConfig A R → ℂ)
    (σ : V → Fin d) :
    liftedCutMap graphEdgeTail graphEdgeHead (graphBondAlphabet A) (graphDependentTensor A)
      R (regionExteriorCut R) (graphRegionalCutBoundary A R x) σ =
      (regionExteriorMultiplicity A R : ℂ) *
        openRegionMap A R (x (fun v ↦ σ v.val)) (fun v ↦ σ v.val) := by
  classical
  change (∑ β : EndpointConfig (graphBondAlphabet A),
    (x (outsidePhysicalToComplement R (outsidePhysicalRestriction R σ))
        (regionCutBoundaryLabel A R (cutRestriction _ _ β)) *
      cutIdentityWeight (graphBondAlphabet A) (regionExteriorCut R) (cutRestriction _ _ β) *
      cutInteriorWeight (graphBondAlphabet A) (regionExteriorCut R) β) *
        ∏ v ∈ R, graphDependentTensor A v (endpointSiteEquiv _ _ _ β v) (σ v)) = _
  rw [sum_cutIdentityWeight_mul (graphBondAlphabet A) (regionExteriorCut R)
    (fun θ ↦ x (outsidePhysicalToComplement R (outsidePhysicalRestriction R σ))
      (regionCutBoundaryLabel A R θ))
    (fun β ↦ ∏ v ∈ R, graphDependentTensor A v (endpointSiteEquiv _ _ _ β v) (σ v))]
  simp only [regionCutBoundaryLabel_diagonal, graphDependentTensor_diagonal]
  have hprod (η : VirtualConfig A) :
      (∏ v ∈ R, A.component v (fun e ↦ η e.val) (σ v)) =
        ∏ w : {w : V // w ∈ R}, A.component w.val (fun e ↦ η e.val) (σ w.val) :=
    Finset.prod_subtype R (fun _ ↦ Iff.rfl) _
  simp_rw [hprod]
  exact sum_regionBoundaryLabel_mul_eq_openRegionMap A R _ _

/-- Actual regional slices supply a literal joint boundary witness. The
positive bond hypothesis only cancels the explicit exterior multiplicity. -/
theorem mem_liftedCutSpace_of_region_slices (A : Tensor Γ d) (R : Finset V)
    (hA : ∀ e, A.bondDim e ≠ 0) {ψ : (V → Fin d) → ℂ}
    (hψ : ∀ τ : RegionPhysicalConfig (d := d) (Finset.univ \ R),
      regionSliceMap R τ ψ ∈ regionGroundSpace A R) :
    ψ ∈ liftedCutSpace graphEdgeTail graphEdgeHead (graphBondAlphabet A)
      (graphDependentTensor A) R (regionExteriorCut R) := by
  classical
  choose x hx using hψ
  have hscaled : (regionExteriorMultiplicity A R : ℂ) • ψ ∈
      liftedCutSpace graphEdgeTail graphEdgeHead (graphBondAlphabet A)
        (graphDependentTensor A) R (regionExteriorCut R) := by
    refine ⟨graphRegionalCutBoundary A R x, ?_⟩
    funext σ
    rw [liftedCutMap_graphRegionalCutBoundary]
    have heq : assembleRegionσ R (fun v ↦ σ v.val) (fun v ↦ σ v.val) = σ := by
      funext v
      simp [assembleRegionσ]
    have hxσ := congrFun (hx (fun v ↦ σ v.val)) (fun v ↦ σ v.val)
    change openRegionMap A R (x (fun v ↦ σ v.val)) (fun v ↦ σ v.val) =
      ψ (assembleRegionσ R (fun v ↦ σ v.val) (fun v ↦ σ v.val)) at hxσ
    rw [hxσ, heq]
    rfl
  have hn : (regionExteriorMultiplicity A R : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (regionExteriorMultiplicity_ne_zero A R hA)
  simpa only [smul_smul, inv_mul_cancel₀ hn, one_smul] using
    Submodule.smul_mem _ (regionExteriorMultiplicity A R : ℂ)⁻¹ hscaled

/-- The existing physical parent space gives all its actual lifted regional
ranges, on the original all-site physical space. -/
theorem regionParentGroundSpace_le_iInf_liftedCutSpace (A : Tensor Γ d)
    (hA : ∀ e, A.bondDim e ≠ 0) {ι : Type*} (R : ι → Finset V) :
    regionParentGroundSpace A R ≤
      ⨅ i, liftedCutSpace graphEdgeTail graphEdgeHead (graphBondAlphabet A)
        (graphDependentTensor A) (R i) (regionExteriorCut (R i)) := by
  intro ψ hψ
  apply (Submodule.mem_iInf _).mpr
  intro i
  apply mem_liftedCutSpace_of_region_slices A (R i) hA
  intro τ
  exact (Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp hψ i) τ

/-- Vertex-covering actual parent constraints give genuine full cut ranges
for the original tensors, without injectivity or an assumed reconstruction. -/
theorem regionParentGroundSpace_le_iInf_cutSpace (A : Tensor Γ d)
    (hA : ∀ e, A.bondDim e ≠ 0) {ι : Type*} (R : ι → Finset V)
    (hcover : ∀ v, ∃ i, v ∈ R i) :
    regionParentGroundSpace A R ≤
      ⨅ i, cutSpace graphEdgeTail graphEdgeHead (graphBondAlphabet A)
        (graphDependentTensor A) (regionExteriorCut (R i)) := by
  rw [← iInf_liftedCutSpace_eq_iInf_cutSpace graphEdgeTail graphEdgeHead
    (graphBondAlphabet A) (graphDependentTensor A) R (fun i ↦ regionExteriorCut (R i))
    (fun i p ↦ mem_regionExteriorCut_of_outside (R i) p) (fun v ↦ Or.inl (hcover v))]
  exact regionParentGroundSpace_le_iInf_liftedCutSpace A hA R

/-- Every vector killed by the actual positive parent Hamiltonian has one
joint boundary witness for each regional cut, using the original site tensors. -/
theorem exists_cutBoundary_of_mem_regionParentKernel (A : Tensor Γ d)
    (hA : ∀ e, A.bondDim e ≠ 0) {ι : Type*} [Fintype ι] (R : ι → Finset V)
    (hcover : ∀ v, ∃ i, v ∈ R i)
    (H : (i : ι) → Matrix (RegionPhysicalConfig (d := d) (R i))
      (RegionPhysicalConfig (d := d) (R i)) ℂ)
    (hH : ∀ i, IsRegionParentInteraction A (R i) (H i))
    {ψ : (V → Fin d) → ℂ}
    (hψ : ψ ∈ (Matrix.mulVecLin
      (ManyBody.Interaction.ofPlace (X := fun _ ↦ Fin d) R H).hamiltonian).ker) (i : ι) :
    ∃ M : CutConfig (regionExteriorCut (R i)) (graphBondAlphabet A) → ℂ,
      ∀ σ, cutCoeff graphEdgeTail graphEdgeHead (graphBondAlphabet A)
        (graphDependentTensor A) (regionExteriorCut (R i)) M σ = ψ σ := by
  rw [ker_hamiltonian_ofPlace A R H hH] at hψ
  exact (mem_cutSpace_iff _ _ _ _ _ _).mp ((Submodule.mem_iInf _).mp
    (regionParentGroundSpace_le_iInf_cutSpace A hA R hcover hψ) i)

section GraphDependentRegionSupport

open ManyBody (Edge)
open scoped Matrix

private abbrev Internal (R : Finset V) := {e : Edge Γ // e.val.1 ∈ R ∧ e.val.2 ∈ R}
private abbrev Noninternal (R : Finset V) := {e : Edge Γ // ¬ (e.val.1 ∈ R ∧ e.val.2 ∈ R)}
private abbrev Boundary (R : Finset V) := {e : Edge Γ // ManyBody.IsRegionBoundaryEdge R e}

omit [Fintype V] [DecidableRel Γ.Adj] in
private theorem boundary_not_internal (R : Finset V) (e : Boundary (Γ := Γ) R) :
    ¬ (e.val.val.1 ∈ R ∧ e.val.val.2 ∈ R) := by
  rcases e.property with h | h
  · exact fun hh => h.2 hh.2
  · exact fun hh => h.1 hh.1

private def regionSplit (A : Tensor Γ d) (R : Finset V) :
    RegionIncidentConfig A R ≃
      ((e : Internal (Γ := Γ) R) → Fin (A.bondDim e.val)) × RegionBoundaryConfig A R where
  toFun η := (fun e ↦ η ⟨e.val, Or.inl e.property.1⟩, regionIncidentBoundaryLabel A R η)
  invFun p e := if hi : e.val.val.1 ∈ R ∧ e.val.val.2 ∈ R then p.1 ⟨e.val, hi⟩ else
    p.2 ⟨e.val, ManyBody.IsRegionIncidentEdge.isRegionBoundaryEdge e.property hi⟩
  left_inv η := by funext e; dsimp only; split_ifs <;> rfl
  right_inv p := by
    apply Prod.ext
    · funext e
      simp [e.property]
    · funext e
      simp [regionIncidentBoundaryLabel, boundary_not_internal R e]

private theorem openRegionWeight_eq_sum_internal (A : Tensor Γ d) (R : Finset V)
    (μ : RegionBoundaryConfig A R) (σ : RegionPhysicalConfig (d := d) R) :
    openRegionWeight A R μ σ =
      ∑ ξ : (e : Internal (Γ := Γ) R) → Fin (A.bondDim e.val),
        regionIncidentWeight A R ((regionSplit A R).symm (ξ, μ)) σ := by
  classical
  unfold openRegionWeight
  rw [← (regionSplit A R).symm.sum_comp, Fintype.sum_prod_type]
  have hb (ξ : (e : Internal (Γ := Γ) R) → Fin (A.bondDim e.val))
      (ζ : RegionBoundaryConfig A R) :
      regionIncidentBoundaryLabel A R ((regionSplit A R).symm (ξ, ζ)) = ζ :=
    congrArg Prod.snd ((regionSplit A R).apply_symm_apply (ξ, ζ))
  simp_rw [hb]
  simp

private def insertedBoundary (A : Tensor Γ d) (R : Finset V)
    (ζ : (e : Noninternal (Γ := Γ) R) → Fin (A.bondDim e.val) × Fin (A.bondDim e.val))
    (e : Boundary (Γ := Γ) R) : Fin (A.bondDim e.val) :=
  if e.val.val.1 ∈ R then (ζ ⟨e.val, boundary_not_internal R e⟩).2
  else (ζ ⟨e.val, boundary_not_internal R e⟩).1

omit [Fintype V] [DecidableRel Γ.Adj] in
private theorem outside_not_internal (R : Finset V) (v : {v : V // v ∉ R})
    (e : IncidentEdge Γ v.val) : ¬ (e.val.val.1 ∈ R ∧ e.val.val.2 ∈ R) := by
  rintro ⟨ht, hh⟩
  rcases e.property with h | h
  · exact v.property (h ▸ ht)
  · exact v.property (h ▸ hh)

private def outsideLabels (A : Tensor Γ d) (R : Finset V)
    (ζ : (e : Noninternal (Γ := Γ) R) → Fin (A.bondDim e.val) × Fin (A.bondDim e.val))
    (v : {v : V // v ∉ R}) (e : IncidentEdge Γ v.val) : Fin (A.bondDim e.val) :=
  if e.val.val.1 = v.val then (ζ ⟨e.val, outside_not_internal R v e⟩).2
  else (ζ ⟨e.val, outside_not_internal R v e⟩).1

private theorem sum_identity_pairs {I : Type*} [Fintype I] [DecidableEq I]
    (D : I → Type*) [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
    (f : ((i : I) → D i × D i) → ℂ) :
    (∑ ξ : (i : I) → D i × D i,
      (∏ i, (1 : Matrix (D i) (D i) ℂ) (ξ i).1 (ξ i).2) * f ξ) =
      ∑ ξ : (i : I) → D i, f (fun i => (ξ i, ξ i)) := by
  classical
  rw [← (endpointPairEquiv D).sum_comp]
  exact sum_identityWeight_mul D (fun β ↦ f (endpointPairEquiv D β))

omit [Fintype V] in
private theorem assembled_region_labels (A : Tensor Γ d) (R : Finset V)
    (ξ : (e : Internal (Γ := Γ) R) → Fin (A.bondDim e.val))
    (ζ : (e : Noninternal (Γ := Γ) R) → Fin (A.bondDim e.val) × Fin (A.bondDim e.val))
    (v : {v : V // v ∈ R}) (e : IncidentEdge Γ v.val) :
    (endpointPairEquiv (graphBondAlphabet A)).symm
      ((Equiv.piEquivPiSubtypeProd
        (fun e : Edge Γ => e.val.1 ∈ R ∧ e.val.2 ∈ R)
        (fun e => Fin (A.bondDim e) × Fin (A.bondDim e))).symm
          ((fun e => (ξ e, ξ e)), ζ)) (graphIncidentEndpoint v.val e).val =
    (regionSplit A R).symm (ξ, insertedBoundary A R ζ)
      ⟨e.val, isRegionIncidentEdge_of_regionVertex R v e⟩ := by
  classical
  by_cases hi : e.val.val.1 ∈ R ∧ e.val.val.2 ∈ R
  · simp [endpointPairEquiv, graphIncidentEndpoint, Equiv.piEquivPiSubtypeProd,
      regionSplit, hi]
  · simp only [endpointPairEquiv, Equiv.coe_fn_symm_mk, graphIncidentEndpoint,
      Equiv.piEquivPiSubtypeProd, hi, ↓reduceDIte, regionSplit, insertedBoundary]
    by_cases ht : e.val.val.1 = v.val
    · simp [ht, v.property]
    · have hh := e.property.resolve_left ht
      have hn : e.val.val.1 ∉ R := fun hn => hi ⟨hn, hh.symm ▸ v.property⟩
      simp [ht, hn]

/-- Independently sized matrices on crossing and exterior edges only change the
virtual boundary. Internal identity matrices retain the actual regional range.
Source: SCP10, Theorem 5.7, local sufficiency of commuting closures. -/
theorem graphDependentNetwork_slice_mem_regionGroundSpace_of_internal_eq_one
    (A : Tensor Γ d)
    (K : (e : Edge Γ) → Matrix (graphBondAlphabet A e) (graphBondAlphabet A e) ℂ)
    (R : Finset V)
    (hK : ∀ e : Edge Γ, e.val.1 ∈ R → e.val.2 ∈ R → K e = 1)
    (τ : RegionPhysicalConfig (d := d) (Finset.univ \ R)) :
    (fun σ => network graphEdgeTail graphEdgeHead (graphBondAlphabet A)
      (graphDependentTensor A) K (assembleRegionσ R σ τ)) ∈ regionGroundSpace A R := by
  classical
  let E := Equiv.piEquivPiSubtypeProd
    (fun e : Edge Γ => e.val.1 ∈ R ∧ e.val.2 ∈ R)
    (fun e => Fin (A.bondDim e) × Fin (A.bondDim e))
  let c : ((e : Noninternal (Γ := Γ) R) →
      Fin (A.bondDim e.val) × Fin (A.bondDim e.val)) → ℂ := fun ζ =>
    (∏ e : Noninternal (Γ := Γ) R, K e.val (ζ e).1 (ζ e).2) *
      ∏ v : {v : V // v ∉ R}, A.component v.val (outsideLabels A R ζ v)
        (τ ⟨v.val, by simp [v.property]⟩)
  have hk (ξ : (e : Internal (Γ := Γ) R) → Fin (A.bondDim e.val) × Fin (A.bondDim e.val))
      (ζ : (e : Noninternal (Γ := Γ) R) → Fin (A.bondDim e.val) × Fin (A.bondDim e.val)) :
      (∏ e, K e (E.symm (ξ, ζ) e).1 (E.symm (ξ, ζ) e).2) =
        (∏ e : Internal (Γ := Γ) R,
          (1 : Matrix (Fin (A.bondDim e.val)) (Fin (A.bondDim e.val)) ℂ) (ξ e).1 (ξ e).2) *
        ∏ e : Noninternal (Γ := Γ) R, K e.val (ζ e).1 (ζ e).2 := by
    rw [← Fintype.prod_subtype_mul_prod_subtype
      (fun e : Edge Γ => e.val.1 ∈ R ∧ e.val.2 ∈ R)]
    congr 1
    · apply Finset.prod_congr rfl
      intro e _
      simp [E, hK e.val e.property.1 e.property.2, e.property]
    · apply Finset.prod_congr rfl
      intro e _
      simp [E, e.property]
  have hv (ξ : (e : Internal (Γ := Γ) R) → Fin (A.bondDim e.val))
      (ζ : (e : Noninternal (Γ := Γ) R) → Fin (A.bondDim e.val) × Fin (A.bondDim e.val))
      (σ : RegionPhysicalConfig (d := d) R) :
      (∏ e : Noninternal (Γ := Γ) R, K e.val (ζ e).1 (ζ e).2) *
        (∏ v, graphDependentTensor A v (endpointSiteEquiv graphEdgeTail graphEdgeHead
          (graphBondAlphabet A) ((endpointPairEquiv (graphBondAlphabet A)).symm
            (E.symm ((fun e => (ξ e, ξ e)), ζ))) v) (assembleRegionσ R σ τ v)) =
      c ζ * regionIncidentWeight A R ((regionSplit A R).symm (ξ, insertedBoundary A R ζ)) σ := by
    have hr : (∏ v : {v : V // v ∈ R}, graphDependentTensor A v.val
          (endpointSiteEquiv graphEdgeTail graphEdgeHead (graphBondAlphabet A)
            ((endpointPairEquiv (graphBondAlphabet A)).symm
              (E.symm ((fun e => (ξ e, ξ e)), ζ))) v.val) (assembleRegionσ R σ τ v.val)) =
        regionIncidentWeight A R ((regionSplit A R).symm (ξ, insertedBoundary A R ζ)) σ := by
      apply Finset.prod_congr rfl
      intro v _
      simp only [assembleRegionσ, v.property, ↓reduceDIte, graphDependentTensor,
        endpointSiteEquiv_apply]
      congr 1
      funext e
      exact assembled_region_labels A R ξ ζ v e
    have ho : (∏ v : {v : V // v ∉ R}, graphDependentTensor A v.val
          (endpointSiteEquiv graphEdgeTail graphEdgeHead (graphBondAlphabet A)
            ((endpointPairEquiv (graphBondAlphabet A)).symm
              (E.symm ((fun e => (ξ e, ξ e)), ζ))) v.val) (assembleRegionσ R σ τ v.val)) =
        ∏ v : {v : V // v ∉ R}, A.component v.val (outsideLabels A R ζ v)
          (τ ⟨v.val, by simp [v.property]⟩) := by
      apply Finset.prod_congr rfl
      intro v _
      simp only [assembleRegionσ, v.property, ↓reduceDIte, graphDependentTensor,
        endpointSiteEquiv_apply]
      congr 1
      funext e
      simp only [endpointPairEquiv, graphIncidentEndpoint, E, Equiv.piEquivPiSubtypeProd,
        Equiv.coe_fn_symm_mk, outside_not_internal R v e, ↓reduceDIte, outsideLabels]
      by_cases ht : e.val.val.1 = v.val <;> simp [ht]
    have hp := Fintype.prod_subtype_mul_prod_subtype (fun v : V => v ∈ R)
      (fun v => graphDependentTensor A v (endpointSiteEquiv graphEdgeTail graphEdgeHead
        (graphBondAlphabet A) ((endpointPairEquiv (graphBondAlphabet A)).symm
          (E.symm ((fun e => (ξ e, ξ e)), ζ))) v) (assembleRegionσ R σ τ v))
    have hi : Subtype.fintype (fun v : V => v ∈ R) = Finset.Subtype.fintype R :=
      Subsingleton.elim _ _
    rw [hi] at hp
    have ht := hp.symm.trans (congrArg₂ (· * ·) hr ho)
    exact (congrArg
      (fun z => (∏ e : Noninternal (Γ := Γ) R, K e.val (ζ e).1 (ζ e).2) * z)
      ht).trans (by dsimp only [c]; ring)
  have heq : (fun σ => network graphEdgeTail graphEdgeHead (graphBondAlphabet A)
      (graphDependentTensor A) K (assembleRegionσ R σ τ)) =
      ∑ ζ : (e : Noninternal (Γ := Γ) R) → Fin (A.bondDim e.val) × Fin (A.bondDim e.val),
        c ζ • openRegionWeight A R (insertedBoundary A R ζ) := by
    funext σ
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    unfold network bondWeight
    rw [← (endpointPairEquiv (graphBondAlphabet A)).symm.sum_comp]
    simp only [endpointPairEquiv, Equiv.coe_fn_symm_mk, Bool.false_eq_true, ↓reduceIte]
    rw [← E.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro ζ _
    simp_rw [hk, mul_assoc]
    rw [sum_identity_pairs]
    calc
      _ = ∑ ξ : (e : Internal (Γ := Γ) R) → Fin (A.bondDim e.val),
          c ζ * regionIncidentWeight A R
            ((regionSplit A R).symm (ξ, insertedBoundary A R ζ)) σ :=
        Finset.sum_congr rfl fun ξ _ ↦ hv ξ ζ σ
      _ = _ := by rw [← Finset.mul_sum, openRegionWeight_eq_sum_internal]
  rw [heq]
  apply Submodule.sum_mem
  intro ζ _
  exact Submodule.smul_mem _ _ (openRegionWeight_mem_regionGroundSpace A R _)

end GraphDependentRegionSupport

end TNLean.PEPS
