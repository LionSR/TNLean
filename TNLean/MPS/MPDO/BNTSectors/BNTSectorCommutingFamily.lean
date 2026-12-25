/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.CanonicalForm.SimpleMPO.BNTMarkovSectorProjectors
public import TNLean.MPS.CanonicalForm.SimpleMPO.CommonWeightAbsorption
public import TNLean.MPS.FundamentalTheorem.PhysicalSupport.GSNNCHOrthogonalSectors
import TNLean.MPS.CanonicalForm.SimpleMPO.PhysicalSupportRestriction
import TNLean.MPS.MPDO.BNTSectors.UncompressedSupportedBond
import TNLean.MPS.Operator.PhysicalSector.InverseMapActiveSectorRecurrence

/-!
# Commuting products on the BNT physical sectors

An injective tensor satisfying saturation of the area law has a positive physical-sector
factorization on the whole one-site space.  Its commuting bond, cut down to the supports of the
factors, lies in the two-site sector of every projection which absorbs the tensor.  For injective
tensors with pairwise orthogonal absorbing projections, such as the absorbed BNT representatives,
the bonds realize the sector MPOs exactly on every periodic chain of length at least two.

## References

* [Cirac--Perez-Garcia--Schuch--Verstraete 2017] arXiv:1606.00608,
  Appendix C.2, equations `PjKiPj` and `generateMPDO`, and Proposition
  `prop3to4`, lines 1733--1792
-/

@[expose] public section

namespace MPOTensor

open scoped ComplexOrder

variable {d D : ℕ}

/-- Injective tensors which satisfy saturation of the area law and are absorbed on both sides by
pairwise orthogonal projections have positive commuting bonds supported on these projections.

Source: arXiv:1606.00608, Appendix C.2, Proposition `3to4`, lines 1570--1594, and equations
`PjKiPj` and `generateMPDO`, lines 1680--1770. -/
theorem nonempty_orthogonalCommutingSectorFamily_of_isSAL
    {g : ℕ} {dim : Fin g → ℕ}
    (K : (s : Fin g) → MPOTensor d (dim s))
    (P : Fin g → Matrix (Fin d) (Fin d) ℂ)
    (hP : ∀ s, IsOrthogonalProjection (P s))
    (hPorth : ∀ {s t}, s ≠ t → P s * P t = 0)
    (hInjective : ∀ s, Kraus.IsInjective (K s))
    (hSupport : ∀ s β α,
      P s * physicalSlice (K s) β α = physicalSlice (K s) β α ∧
        physicalSlice (K s) β α * P s = physicalSlice (K s) β α)
    (hSAL : ∀ s, IsSAL (K s)) :
    Nonempty (OrthogonalCommutingSectorFamily K) := by
  choose F hF using fun s ↦
    exists_positive_physicalSectorFactorization_of_isSAL (K s) (hInjective s) (hSAL s)
  exact nonempty_orthogonalCommutingSectorFamily_uncompressed K P hP hPorth hInjective hSupport F hF

/-- Saturation of the area law for every absorbed BNT representative gives a
family of positive commuting bond products supported on the corresponding
pairwise orthogonal BNT projectors.

The hypotheses preceding `hSectorSAL` are precisely the data selecting the
BNT physical projectors. The sectorwise SAL hypothesis is established from
the simple-MPDO hypotheses in
`commonWeightAbsorbedBasis_isSAL_of_sameMPV₂Pos`.

This constructs the sector family used in the later GSNNCH direct sum.

**Scope restriction (projector-selection and sectorwise-SAL hypotheses):** The
theorem assumes more than the five blockwise identities printed in CPSV16
Appendix C.2, Proposition `prop3to4`, lines 1786--1796.  See
`docs/paper-gaps/cpsv16_gsnnch_sector_decomposition.tex`. -/
theorem nonempty_orthogonalCommutingSectorFamily_of_bntSectorSAL
    (S : MPSTensor.SectorDecomposition (Fin d × Fin d))
    (hWeight : ∀ (j : Fin S.basisCount) (q q' : Fin (S.copies j)),
      S.weight j q = S.weight j q')
    {R : (s : Fin S.basisCount) →
      Matrix (Fin (S.basisDim s)) (Fin (S.basisDim s)) ℂ}
    {ρ : Matrix (Fin d × Fin d × Fin d) (Fin d × Fin d × Fin d) ℂ}
    {C : Matrix (MPSTensor.BlockEntryIndex S.basisDim) (Fin d × Fin d) ℂ}
    (hC : MPSTensor.IsMPOBlockLeftInverse
      (fun j ↦ S.basis j) C)
    (hρ : IsThreeSiteFamilyClosure (fun j ↦ S.basis j) R ρ)
    (hη : EtaStructure ρ) (hR : ∀ s : Fin S.basisCount, R s ≠ 0)
    (hSpan : MPSTensor.WordTupleSpanTop S.basis 1)
    (hSectorSAL : ∀ s : Fin S.basisCount,
      IsSAL (S.commonWeightAbsorbedBasis hWeight s)) :
    Nonempty (OrthogonalCommutingSectorFamily
      (fun s ↦ S.commonWeightAbsorbedBasis hWeight s)) :=
  nonempty_orthogonalCommutingSectorFamily_of_isSAL _
    (fun s ↦ bntSectorProjection hC hρ hη hR s)
    (fun s ↦ bntSectorProjection_isOrthogonal hC hρ hη hR s)
    (fun hst ↦ bntSectorProjection_mul_eq_zero hC hρ hη hR hst)
    (fun s ↦ commonWeightAbsorbedBasis_isInjective S hWeight hSpan s)
    (fun s ↦ bntSectorProjection_twoSided_physicalSlice_commonWeightAbsorbedBasis
      S hWeight hC hρ hη hR s)
    hSectorSAL

/-- Once the absorbed BNT representatives satisfy SAL, their supported
commuting products assemble with the natural BNT multiplicities to give the
GSNNCH form of the original tensor.

This is a sufficient-condition theorem obtained after the physical projectors,
sectorwise SAL witnesses, supported bonds, and exact sector products have been
constructed.

**Scope restriction (supplied BNT sectors):** The hypotheses are stronger
than the five blockwise identities printed in CPSV16 Appendix C.2,
Proposition `prop3to4`, lines 1786--1796.  See
`docs/paper-gaps/cpsv16_gsnnch_sector_decomposition.tex`. -/
theorem hasGSNNCHForm_of_bntSectorSAL
    (M : MPOTensor d D) (S : MPSTensor.SectorDecomposition (Fin d × Fin d))
    (hM : MPTensor.SameMPV₂Pos M S.toTensor)
    (hWeight : ∀ (j : Fin S.basisCount) (q q' : Fin (S.copies j)),
      S.weight j q = S.weight j q')
    {R : (s : Fin S.basisCount) →
      Matrix (Fin (S.basisDim s)) (Fin (S.basisDim s)) ℂ}
    {ρ : Matrix (Fin d × Fin d × Fin d) (Fin d × Fin d × Fin d) ℂ}
    {C : Matrix (MPSTensor.BlockEntryIndex S.basisDim) (Fin d × Fin d) ℂ}
    (hC : MPSTensor.IsMPOBlockLeftInverse
      (fun j ↦ S.basis j) C)
    (hρ : IsThreeSiteFamilyClosure (fun j ↦ S.basis j) R ρ)
    (hη : EtaStructure ρ) (hR : ∀ s : Fin S.basisCount, R s ≠ 0)
    (hSpan : MPSTensor.WordTupleSpanTop S.basis 1)
    (hSectorSAL : ∀ s : Fin S.basisCount,
      IsSAL (S.commonWeightAbsorbedBasis hWeight s)) :
    HasGSNNCHForm M := by
  obtain ⟨F⟩ :=
    nonempty_orthogonalCommutingSectorFamily_of_bntSectorSAL
      S hWeight hC hρ hη hR hSpan hSectorSAL
  exact hasGSNNCHForm_of_commonWeightAbsorbedBasis
    M S hM hWeight F

end MPOTensor
