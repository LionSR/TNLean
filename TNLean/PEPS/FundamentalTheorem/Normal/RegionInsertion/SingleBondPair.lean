/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.FundamentalTheorem.Normal.RegionInsertion.WindowExtension
public import TNLean.PEPS.FundamentalTheorem.Injective.EndOperationComposition
import TNLean.PEPS.FundamentalTheorem.Injective.TwoBlockTensor

/-!
# Two regions joined by a single bond

Let `R` and `T` be disjoint regions of a graph with exactly one edge `e` between them, and let
`S = R ∪ T`. Then `∂R = {e} ⊔ (∂R ∩ ∂S)`, `∂T = {e} ⊔ (∂T ∩ ∂S)` and
`∂S = (∂R ∩ ∂S) ⊔ (∂T ∩ ∂S)`. In these coordinates the extension to `S` of an insert `C` on
`R` is, up to a normalization, the contraction of `C` with the blocked tensor of `T` over the
index `k` of `e`:
`Ext C (η_R, η_T) = Λ_R⁻¹ ∑ₖ C (k, η_R) A_T (k, η_T)`.
If inserts `C` on `R` and `C'` on `T` have the same extension up to these normalizations, the two
contractions agree, and injectivity of `R` and `T` gives a unique matrix `X` on `e` with
`C = A_R X` and `C' = X A_T`.

The situation is symmetric in `R` and `T` (`IsSingleBondPair.symm`), so every statement is
proved for `R` only.

Source: arXiv:1804.04964, the comparison of the two ends in Lemma 5 at lines 2213--2252 and the
two highlighted regions at lines 2415--2444 of `Papers/1804.04964/paper_normal.tex`.
-/

@[expose] public section

open ManyBody (Edge)

open scoped BigOperators Matrix

namespace TNLean
namespace PEPS

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}

/-- The regions `R` and `T` are disjoint with union `S`, and `e` is the only edge between
them. -/
structure IsSingleBondPair (R T S : Finset V) (e : Edge G) : Prop where
  /-- The two regions are disjoint. -/
  disjoint : Disjoint R T
  /-- The two regions cover `S`. -/
  union_eq : R ∪ T = S
  /-- The edge `e` is the only boundary edge of both regions. -/
  crossing (f : Edge G) : (ManyBody.IsRegionBoundaryEdge (G := G) R f ∧
    ManyBody.IsRegionBoundaryEdge (G := G) T f) ↔ f = e

/-- The labels of the boundary edges of `R` other than `f`. -/
abbrev AwayBoundaryConfig (A : Tensor G d) (R : Finset V)
    (f : {f : Edge G // ManyBody.IsRegionBoundaryEdge (G := G) R f}) :=
  (g : {g : {g : Edge G // ManyBody.IsRegionBoundaryEdge (G := G) R g} // g ≠ f}) →
    Fin (A.bondDim g.val.val)

/-- Separate one boundary bond coordinate from the remaining boundary coordinates. -/
noncomputable def regionBoundaryConfigSplitAt (A : Tensor G d) (R : Finset V)
    (f : {f : Edge G // ManyBody.IsRegionBoundaryEdge (G := G) R f}) :
    RegionBoundaryConfig (G := G) A R ≃ Fin (A.bondDim f.val) × AwayBoundaryConfig A R f :=
  Equiv.piSplitAt f (fun g ↦ Fin (A.bondDim g.val))

namespace IsSingleBondPair

variable {R T S : Finset V} {e : Edge G}

omit [Fintype V] [DecidableRel G.Adj] in
/-- The two regions may be exchanged. -/
theorem symm (h : IsSingleBondPair (G := G) R T S e) : IsSingleBondPair (G := G) T R S e :=
  ⟨h.disjoint.symm, by rw [Finset.union_comm, h.union_eq], fun f ↦ by rw [and_comm, h.crossing]⟩

variable (h : IsSingleBondPair (G := G) R T S e)
include h

omit [Fintype V] [DecidableRel G.Adj] in
/-- The first region lies in the union. -/
theorem subset : R ⊆ S := h.union_eq ▸ Finset.subset_union_left

omit [Fintype V] [DecidableRel G.Adj] in
/-- Removing the first region from the union leaves the second. -/
theorem sdiff_eq : S \ R = T := by
  rw [← h.union_eq, Finset.union_sdiff_cancel_left h.disjoint]

omit [Fintype V] [DecidableRel G.Adj] in
/-- The common bond is a boundary edge of the first region. -/
theorem isRegionBoundaryEdge : ManyBody.IsRegionBoundaryEdge (G := G) R e :=
  ((h.crossing e).mpr rfl).1

omit [Fintype V] [DecidableRel G.Adj] in
/-- The boundary edges of the union are the boundary edges of the two regions other than the
common bond. -/
theorem isRegionBoundaryEdge_union_iff (f : Edge G) :
    ManyBody.IsRegionBoundaryEdge (G := G) S f ↔
      (ManyBody.IsRegionBoundaryEdge (G := G) R f ∨
        ManyBody.IsRegionBoundaryEdge (G := G) T f) ∧ f ≠ e := by
  have hd := Finset.disjoint_left.mp h.disjoint
  have h₁ := @hd f.val.1
  have h₂ := @hd f.val.2
  rw [← h.union_eq, Ne, ← h.crossing f]
  simp only [ManyBody.IsRegionBoundaryEdge, Finset.mem_union]
  tauto

/-- The boundary edge `e` of the first region. -/
abbrev bond : {f : Edge G // ManyBody.IsRegionBoundaryEdge (G := G) R f} :=
  ⟨e, h.isRegionBoundaryEdge⟩

/-- The labels that a boundary configuration of the union gives to the external edges of the
first region. -/
def awayLabels (A : Tensor G d) (ν : RegionBoundaryConfig (G := G) A S) :
    AwayBoundaryConfig A R h.bond :=
  fun f ↦ ν ⟨f.val.val, (h.isRegionBoundaryEdge_union_iff _).mpr
    ⟨.inl f.val.property, fun he ↦ f.property (Subtype.ext he)⟩⟩

omit [Fintype V] in
/-- The external labels of the two regions are independent. -/
theorem exists_awayLabels_eq (A : Tensor G d) (η : AwayBoundaryConfig A R h.bond)
    (η' : AwayBoundaryConfig A T h.symm.bond) :
    ∃ ν, h.awayLabels A ν = η ∧ h.symm.awayLabels A ν = η' := by
  refine ⟨fun f ↦ if hR : ManyBody.IsRegionBoundaryEdge (G := G) R f.val then
      η ⟨⟨f.val, hR⟩, fun he ↦
        ((h.isRegionBoundaryEdge_union_iff _).mp f.property).2 (congrArg Subtype.val he)⟩
    else η' ⟨⟨f.val, ((h.isRegionBoundaryEdge_union_iff _).mp f.property).1.resolve_left hR⟩,
      fun he ↦ ((h.isRegionBoundaryEdge_union_iff _).mp f.property).2 (congrArg Subtype.val he)⟩,
    funext fun f ↦ dite_eq_left f.val.property, funext fun f ↦ dite_eq_right fun hR ↦
      f.property (Subtype.ext ((h.crossing _).mp ⟨hR, f.val.property⟩))⟩

/-- The normalization of an extension from `R` to `S`: the bond dimensions of the edges that do
not leave `S`, times those of the external edges of `R`. -/
noncomputable def extensionNorm (A : Tensor G d) : ℕ :=
  regionInteriorBondProd (G := G) A (Finset.univ \ S) *
    (nestedThreeBlockGeometry h.subset).swapBlueComplement.blueRedCrossingBondProd A

/-- The external edges of `R` are its boundary edges other than `e`, so the normalization times
the dimension of `e` is a product over the whole boundary of `R`. -/
theorem extensionNorm_mul_bondDim (A : Tensor G d) :
    h.extensionNorm A * A.bondDim e =
      regionInteriorBondProd (G := G) A (Finset.univ \ S) *
        ∏ f ∈ Finset.univ.filter (fun f : Edge G ↦ ManyBody.IsRegionBoundaryEdge (G := G) R f),
          A.bondDim f := by
  have he : e ∈ Finset.univ.filter
      (fun f : Edge G ↦ ManyBody.IsRegionBoundaryEdge (G := G) R f) := by
    simpa using h.isRegionBoundaryEdge
  rw [extensionNorm, mul_assoc, ← Finset.prod_erase_mul _ _ he,
    ThreeBlockGeometry.blueRedCrossingBondProd]
  congr 2
  refine Finset.prod_congr (Finset.ext fun f ↦ ?_) fun _ _ ↦ rfl
  have hS := h.isRegionBoundaryEdge_union_iff f
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
  change (ManyBody.IsRegionBoundaryEdge (G := G) R f ∧
    ManyBody.IsRegionBoundaryEdge (G := G) (Finset.univ \ S) f) ↔ _
  rw [isRegionBoundaryEdge_compl_iff]
  tauto

theorem extensionNorm_ne_zero (A : Tensor G d) (hpos : ∀ f, 0 < A.bondDim f) :
    (h.extensionNorm A : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (mul_ne_zero (regionInteriorBondProd_pos A _ hpos).ne'
    (Finset.prod_pos fun f _ ↦ hpos f).ne')

/-- **The coupling to the second region.** After the normalization of `extendInsert`, the
coefficient that couples the boundary labels of `R` to those of `S` vanishes unless they agree on
the external edges of `R`, and is then the blocked tensor of `T`. -/
theorem normalized_threeBlockBlueCoeff (A : Tensor G d) (hpos : ∀ f, 0 < A.bondDim f)
    (μ : RegionBoundaryConfig (G := G) A R) (ν : RegionBoundaryConfig (G := G) A S)
    (σ : RegionPhysicalConfig (V := V) (d := d) S) :
    (regionInteriorBondProd (G := G) A (Finset.univ \ S) : ℂ)⁻¹ *
        (nestedThreeBlockGeometry h.subset).threeBlockBlueCoeff
          (regionComplementBoundaryConfig (G := G) A R μ)
          (restrictSubRegionσ Finset.sdiff_subset σ)
          (regionComplementBoundaryConfig (G := G) A S ν) =
      if (regionBoundaryConfigSplitAt A R h.bond μ).2 = h.awayLabels A ν then
        (h.extensionNorm A : ℂ)⁻¹ * regionBlockedWeight (G := G) A T
          ((regionBoundaryConfigSplitAt A T h.symm.bond).symm
            (μ h.bond, h.symm.awayLabels A ν))
          (restrictSubRegionσ h.symm.subset σ)
      else 0 := by
  let g := nestedThreeBlockGeometry h.subset
  split_ifs with hc
  · -- a global configuration carrying both labels
    let q : VirtualConfig A := fun f ↦
      if hR : ManyBody.IsRegionBoundaryEdge (G := G) R f then μ ⟨f, hR⟩
      else if hS : ManyBody.IsRegionBoundaryEdge (G := G) S f then ν ⟨f, hS⟩
      else ⟨0, hpos f⟩
    have hqR (f) (hR : ManyBody.IsRegionBoundaryEdge (G := G) R f) : q f = μ ⟨f, hR⟩ :=
      dite_eq_left hR
    have hqS (f) (hS : ManyBody.IsRegionBoundaryEdge (G := G) S f) : q f = ν ⟨f, hS⟩ := by
      by_cases hR : ManyBody.IsRegionBoundaryEdge (G := G) R f
      · exact (hqR f hR).trans (congrFun hc ⟨⟨f, hR⟩, fun he ↦
          ((h.isRegionBoundaryEdge_union_iff _).mp hS).2 (congrArg Subtype.val he)⟩)
      · exact (dite_eq_right hR).trans (dite_eq_left hS)
    have hfactor := g.crossingBondProd_smul_threeBlockBlueCoeff_eq_regionBlockedWeight (A := A)
      (regionComplementBoundaryConfig (G := G) A R μ)
      (regionComplementBoundaryConfig (G := G) A S ν) (restrictSubRegionσ Finset.sdiff_subset σ) q
      (funext fun f ↦ hqR f.val ((isRegionBoundaryEdge_compl_iff R f.val).mp f.property))
      (funext fun f ↦ hqS f.val ((isRegionBoundaryEdge_compl_iff S f.val).mp f.property))
    have hlabel : regionBoundaryLabel (G := G) A T q =
      (regionBoundaryConfigSplitAt A T h.symm.bond).symm
        (μ h.bond, h.symm.awayLabels A ν) := by
      rw [Equiv.eq_symm_apply]
      exact Prod.ext (hqR e h.isRegionBoundaryEdge)
        (funext fun f ↦ hqS f.val.val ((h.isRegionBoundaryEdge_union_iff _).mpr
          ⟨.inr f.val.property, fun he ↦ f.property (Subtype.ext he)⟩))
    rw [regionBlockedWeight_congr (A := A) (show g.blue = T from h.sdiff_eq)] at hfactor
    change _ = regionBlockedWeight (G := G) A T (regionBoundaryLabel (G := G) A T q)
      (restrictSubRegionσ h.symm.subset σ) at hfactor
    rw [hlabel, smul_eq_mul] at hfactor
    have hne : (g.swapBlueComplement.blueRedCrossingBondProd A : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Finset.prod_pos fun f _ ↦ hpos f).ne'
    rw [← hfactor, extensionNorm, Nat.cast_mul, mul_inv, mul_assoc]
    exact congrArg _ (inv_mul_cancel_left₀ hne _).symm
  · refine mul_eq_zero_of_right _
      (g.threeBlockBlueCoeff_eq_zero_of_no_compatible_boundary _ _ _ fun ⟨q, hR, hS⟩ ↦
        hc (funext fun f ↦ ?_))
    have h₁ := congrFun hR (regionBoundaryEdgeToCompl (G := G) R f.val)
    have h₂ := congrFun hS (regionBoundaryEdgeToCompl (G := G) S ⟨f.val.val,
      (h.isRegionBoundaryEdge_union_iff _).mpr
        ⟨.inl f.val.property, fun he ↦ f.property (Subtype.ext he)⟩⟩)
    rw [regionComplementBoundaryConfig_apply_toCompl] at h₁ h₂
    exact h₁.symm.trans h₂

/-- **The extension of an insert is a contraction over the common bond.** -/
theorem extendInsert_eq (A : Tensor G d) (hpos : ∀ f, 0 < A.bondDim f)
    (C : RegionInsert (G := G) (d := d) A R) (ν : RegionBoundaryConfig (G := G) A S)
    (σ : RegionPhysicalConfig (V := V) (d := d) S) :
    extendInsert (G := G) h.subset C ν σ = (h.extensionNorm A : ℂ)⁻¹ *
      ∑ k, C ((regionBoundaryConfigSplitAt A R h.bond).symm (k, h.awayLabels A ν))
          (restrictSubRegionσ h.subset σ) *
        regionBlockedWeight (G := G) A T
          ((regionBoundaryConfigSplitAt A T h.symm.bond).symm (k, h.symm.awayLabels A ν))
          (restrictSubRegionσ h.symm.subset σ) := by
  classical
  simp only [extendInsert, Finset.mul_sum]
  rw [← (regionBoundaryConfigSplitAt A R h.bond).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [mul_left_comm _ (C _ _), h.normalized_threeBlockBlueCoeff A hpos,
    Equiv.apply_symm_apply, mul_ite, mul_zero]
  simp [regionBoundaryConfigSplitAt]

/-- The normalizations of the extensions from the two regions differ by the factor between the
two contractions of a region with its complement: both products are the product of all bond
dimensions times that over the edges that do not leave `S`, divided by the dimension of `e`. -/
theorem interiorBondProd_mul_extensionNorm (A : Tensor G d) (hpos : ∀ f, 0 < A.bondDim f) :
    regionInteriorBondProd (G := G) A R * h.extensionNorm A =
      regionInteriorBondProd (G := G) A T * h.symm.extensionNorm A := by
  have hall (R : Finset V) : regionInteriorBondProd (G := G) A R *
      ∏ f ∈ Finset.univ.filter (fun f : Edge G ↦ ManyBody.IsRegionBoundaryEdge (G := G) R f),
        A.bondDim f = ∏ f, A.bondDim f := by
    rw [mul_comm]
    exact Finset.prod_filter_mul_prod_filter_not _ _ _
  refine Nat.eq_of_mul_eq_mul_right (hpos e) ?_
  rw [mul_assoc, mul_assoc, extensionNorm_mul_bondDim, extensionNorm_mul_bondDim,
    mul_left_comm, hall, mul_left_comm, hall]

/-- **Equal extensions are equal contractions.** Up to the two normalizations, inserts on the two
regions have the same extension to the union exactly when their contractions with the blocked
tensors over the common bond agree, for all external labels. -/
theorem extendInsert_eq_iff (A : Tensor G d) (hpos : ∀ f, 0 < A.bondDim f)
    (C : RegionInsert (G := G) (d := d) A R) (C' : RegionInsert (G := G) (d := d) A T) :
    (h.extensionNorm A : ℂ) • extendInsert (G := G) h.subset C =
        (h.symm.extensionNorm A : ℂ) • extendInsert (G := G) h.symm.subset C' ↔
      ∀ η σ η' σ', ∑ k, C ((regionBoundaryConfigSplitAt A R h.bond).symm (k, η)) σ *
          regionBlockedWeight (G := G) A T
            ((regionBoundaryConfigSplitAt A T h.symm.bond).symm (k, η')) σ' =
        ∑ k, regionBlockedWeight (G := G) A R
            ((regionBoundaryConfigSplitAt A R h.bond).symm (k, η)) σ *
          C' ((regionBoundaryConfigSplitAt A T h.symm.bond).symm (k, η')) σ' := by
  have key {R T : Finset V} (h : IsSingleBondPair (G := G) R T S e)
      (C : RegionInsert (G := G) (d := d) A R) (ν : RegionBoundaryConfig (G := G) A S)
      (τ : RegionPhysicalConfig (V := V) (d := d) S) :
      ((h.extensionNorm A : ℂ) • extendInsert (G := G) h.subset C) ν τ = _ :=
    (congrArg _ (h.extendInsert_eq A hpos C ν τ)).trans
      (mul_inv_cancel_left₀ (h.extensionNorm_ne_zero A hpos) _)
  refine ⟨fun heq η σ η' σ' ↦ ?_, fun heq ↦ funext fun ν ↦ funext fun τ ↦
    (key h C ν τ).trans <| ((heq _ _ _ _).trans
      (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)).trans (key h.symm C' ν τ).symm⟩
  let τ : RegionPhysicalConfig (V := V) (d := d) S := fun w ↦
    if hw : w.val ∈ R then σ ⟨w.val, hw⟩
    else σ' ⟨w.val, h.sdiff_eq ▸ Finset.mem_sdiff.mpr ⟨w.property, hw⟩⟩
  have hσ : restrictSubRegionσ h.subset τ = σ := funext fun w ↦ dite_eq_left w.property
  have hσ' : restrictSubRegionσ h.symm.subset τ = σ' := funext fun w ↦
    dite_eq_right fun hw ↦ Finset.disjoint_left.mp h.disjoint hw w.property
  obtain ⟨ν, rfl, rfl⟩ := h.exists_awayLabels_eq A η η'
  have hp := (key h C ν τ).symm.trans ((congrFun (congrFun heq ν) τ).trans (key h.symm C' ν τ))
  rw [hσ, hσ'] at hp
  exact hp.trans (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)

omit h in
/-- The blocked tensors of an injective region, indexed by the label of one boundary bond and read
as functions of the other labels and the physical configuration, are linearly independent. -/
theorem _root_.TNLean.PEPS.RegionBlockedTensorInjective.linearIndependent_splitAt
    {A : Tensor G d} (hR : RegionBlockedTensorInjective (G := G) A R)
    (hpos : ∀ f, 0 < A.bondDim f)
    (f : {f : Edge G // ManyBody.IsRegionBoundaryEdge (G := G) R f}) :
    LinearIndependent ℂ (fun k ↦ fun p : AwayBoundaryConfig A R f ×
      RegionPhysicalConfig (V := V) (d := d) R ↦
        regionBlockedWeight (G := G) A R
          ((regionBoundaryConfigSplitAt A R f).symm (k, p.1)) p.2) := by
  let η : AwayBoundaryConfig A R f := fun g ↦ ⟨0, hpos g.val.val⟩
  refine LinearIndependent.of_comp
    (LinearMap.funLeft ℂ ℂ fun σ : RegionPhysicalConfig (V := V) (d := d) R ↦ (η, σ)) ?_
  exact LinearIndependent.comp hR (fun k ↦ (regionBoundaryConfigSplitAt A R f).symm (k, η))
    fun k k' hk ↦ congrArg Prod.fst ((regionBoundaryConfigSplitAt A R f).symm.injective hk)

/-- **The virtual operation on the common bond.** Let `R` and `T` be injective. If operations `O₁`
and `O₃` on the blocked tensors of `R` and `T` have the same extension to the union, up to the
two normalizations, then there is a unique matrix on the common bond that both realize, `O₃` in
the transposed orientation. Nothing is assumed about the union or its complement.

Source: arXiv:1804.04964, Lemma 5, lines 2213--2252, and lines 2415--2444 of
`Papers/1804.04964/paper_normal.tex`. -/
theorem existsUnique_virtualOperation_of_smul_eq (A : Tensor G d) (hpos : ∀ f, 0 < A.bondDim f)
    (hR : RegionBlockedTensorInjective (G := G) A R)
    (hT : RegionBlockedTensorInjective (G := G) A T)
    (O₁ : Module.End ℂ (RegionPhysicalConfig (V := V) (d := d) R → ℂ))
    (O₃ : Module.End ℂ (RegionPhysicalConfig (V := V) (d := d) T → ℂ))
    (heq : (h.extensionNorm A : ℂ) •
        extendInsert (G := G) h.subset (fun μ ↦ O₁ (regionBlockedWeight (G := G) A R μ)) =
      (h.symm.extensionNorm A : ℂ) •
        extendInsert (G := G) h.symm.subset (fun μ ↦ O₃ (regionBlockedWeight (G := G) A T μ))) :
    ∃! X : Matrix (Fin (A.bondDim e)) (Fin (A.bondDim e)) ℂ,
      (∀ η, IsO1VirtualOperation (fun k ↦ regionBlockedWeight (G := G) A R
          ((regionBoundaryConfigSplitAt A R h.bond).symm (k, η))) O₁ X) ∧
      ∀ η, IsO3TransposeVirtualOperation (fun k ↦ regionBlockedWeight (G := G) A T
          ((regionBoundaryConfigSplitAt A T h.symm.bond).symm (k, η))) O₃ X := by
  have hcontract := (h.extendInsert_eq_iff A hpos _ _).mp heq
  obtain ⟨X, hX, hu⟩ := existsUnique_virtualOperation_of_endPair
    (fun k (p : _ × _) ↦ regionBlockedWeight (G := G) A R
      ((regionBoundaryConfigSplitAt A R h.bond).symm (k, p.1)) p.2)
    (fun k p ↦ O₁ (regionBlockedWeight (G := G) A R
      ((regionBoundaryConfigSplitAt A R h.bond).symm (k, p.1))) p.2)
    (fun k (p : _ × _) ↦ regionBlockedWeight (G := G) A T
      ((regionBoundaryConfigSplitAt A T h.symm.bond).symm (k, p.1)) p.2)
    (fun k p ↦ O₃ (regionBlockedWeight (G := G) A T
      ((regionBoundaryConfigSplitAt A T h.symm.bond).symm (k, p.1))) p.2)
    (hR.linearIndependent_splitAt hpos h.bond) (hT.linearIndependent_splitAt hpos h.symm.bond)
    fun p p' ↦ hcontract p.1 p.2 p'.1 p'.2
  refine ⟨X, ⟨fun η k ↦ funext fun σ ↦ ?_, fun η k ↦ funext fun σ ↦ ?_⟩, fun Y hY ↦ hu Y
    ⟨fun k p ↦ ?_, fun k p ↦ ?_⟩⟩
  · rw [hX.1 k (η, σ), Finset.sum_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  · rw [hX.2 k (η, σ), Finset.sum_apply]
    rfl
  · rw [hY.1 p.1 k, Finset.sum_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  · rw [hY.2 p.1 k, Finset.sum_apply]
    rfl

/-- **The virtual operation on the common bond, equal boundaries.** Let `R` and `T` be injective,
with equal products of bond dimensions over their boundaries, so that the two normalizations
cancel. If operations `O₁` and `O₃` on the blocked
tensors of `R` and `T` have the same extension to the union, then there is a unique matrix on the
common bond that both realize, `O₃` in the transposed orientation. Nothing is assumed about the
union or its complement.

Source: arXiv:1804.04964, Lemma 5, lines 2213--2252, and lines 2415--2444 of
`Papers/1804.04964/paper_normal.tex`. -/
theorem existsUnique_virtualOperation (A : Tensor G d) (hpos : ∀ f, 0 < A.bondDim f)
    (hbond : ∏ f ∈ Finset.univ.filter
        (fun f : Edge G ↦ ManyBody.IsRegionBoundaryEdge (G := G) R f), A.bondDim f =
      ∏ f ∈ Finset.univ.filter
        (fun f : Edge G ↦ ManyBody.IsRegionBoundaryEdge (G := G) T f), A.bondDim f)
    (hR : RegionBlockedTensorInjective (G := G) A R)
    (hT : RegionBlockedTensorInjective (G := G) A T)
    (O₁ : Module.End ℂ (RegionPhysicalConfig (V := V) (d := d) R → ℂ))
    (O₃ : Module.End ℂ (RegionPhysicalConfig (V := V) (d := d) T → ℂ))
    (heq : extendInsert (G := G) h.subset (fun μ ↦ O₁ (regionBlockedWeight (G := G) A R μ)) =
      extendInsert (G := G) h.symm.subset (fun μ ↦ O₃ (regionBlockedWeight (G := G) A T μ))) :
    ∃! X : Matrix (Fin (A.bondDim e)) (Fin (A.bondDim e)) ℂ,
      (∀ η, IsO1VirtualOperation (fun k ↦ regionBlockedWeight (G := G) A R
          ((regionBoundaryConfigSplitAt A R h.bond).symm (k, η))) O₁ X) ∧
      ∀ η, IsO3TransposeVirtualOperation (fun k ↦ regionBlockedWeight (G := G) A T
          ((regionBoundaryConfigSplitAt A T h.symm.bond).symm (k, η))) O₃ X := by
  refine h.existsUnique_virtualOperation_of_smul_eq A hpos hR hT O₁ O₃ ?_
  have hnorm : h.symm.extensionNorm A = h.extensionNorm A :=
    Nat.eq_of_mul_eq_mul_right (hpos e)
      (by rw [extensionNorm_mul_bondDim, extensionNorm_mul_bondDim, hbond])
  rw [heq, hnorm]

end IsSingleBondPair

end PEPS
end TNLean
