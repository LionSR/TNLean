/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.CanonicalForm.SimpleMPO.CommonWeightAbsorption
public import TNLean.MPS.FundamentalTheorem.PhysicalSupport.GSNNCHOrthogonalSectors
public import TNLean.MPS.Operator.DensityOperator.AreaLaw
public import TNLean.MPS.Operator.DensityOperator.ZCL
public import TNLean.MPS.Tensor.DirectSum.BlockGauge
public import TNLean.MPS.Tensor.Gauge.WordTupleGauge
import TNLean.MPS.CanonicalForm.SimpleMPO.BNTProjectorSelection
import TNLean.MPS.CanonicalForm.SimpleMPO.PhysicalSupportRestriction
import TNLean.MPS.CanonicalForm.SimpleMPO.SimpleTensor
import TNLean.MPS.MPDO.BNTSectors.BNTSectorAreaLaw
import TNLean.MPS.MPDO.BNTSectors.UncompressedSupportedBond
import TNLean.MPS.Operator.PhysicalSector.InverseMapActiveSectorRecurrence

/-!
# Commuting products on the BNT physical sectors

An injective tensor satisfying saturation of the area law has a positive physical-sector
factorization on the whole one-site space.  Its commuting bond, cut down to the supports of the
factors, lies in the two-site sector of every projection which absorbs the tensor.  For injective
tensors with pairwise orthogonal absorbing projections, the bonds realize the sector MPOs exactly
on every periodic chain of length at least two.  For a simple tensor satisfying SAL and ZCL the
absorbed BNT representatives are such tensors, so the tensor has the GSNNCH form
(`MPOTensor.hasGSNNCHForm_of_isSAL_of_isSourceZCL`).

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

/-- For a simple tensor `M` satisfying SAL and ZCL, the copies of each basis tensor carry one
weight, and the basis tensors with these weights absorbed have positive commuting bonds on
pairwise orthogonal one-site subspaces. The bonds do not depend on the chain length.

The hypotheses on `M` are those of `hasGSNNCHForm_of_isSAL_of_isSourceZCL`.

Source: arXiv:1606.00608, Appendix C.2, lines 1628--1797. -/
theorem exists_orthogonalCommutingSectorFamily_of_isSAL_of_isSourceZCL
    (M : MPOTensor d D) (S : MPSTensor.SectorDecomposition (Fin d × Fin d))
    (hTotal : S.totalDim = D)
    (X : (s : Fin S.totalCopies) → GL (Fin (S.flatDim s)) ℂ)
    (hEq : ∀ i : Fin d × Fin d,
      M i =
        cast (by rw [hTotal] :
            Matrix (Fin S.totalDim) (Fin S.totalDim) ℂ =
              Matrix (Fin D) (Fin D) ℂ)
          ((MPSTensor.globalGaugeOfBlocks X :
                Matrix (Fin S.totalDim) (Fin S.totalDim) ℂ) *
            S.toTensor i *
            (((MPSTensor.globalGaugeOfBlocks X)⁻¹ :
                GL (Fin S.totalDim) ℂ) :
              Matrix (Fin S.totalDim) (Fin S.totalDim) ℂ)))
    (hnonNil : ∀ j, ¬ IsNilpotent (physTraceTransfer (S.basis j)))
    (hSpan : MPSTensor.WordTupleSpanTop S.basis 1)
    (hSAL : IsSAL M) (hZCL : IsSourceZCL M) :
    ∃ hWeight : ∀ (j : Fin S.basisCount) (q q' : Fin (S.copies j)), S.weight j q = S.weight j q',
      Nonempty (OrthogonalCommutingSectorFamily
        fun s ↦ S.commonWeightAbsorbedBasis hWeight s) := by
  subst D
  have hWeight := weight_copy_independent_of_isSourceZCL S rfl X hEq hZCL hnonNil
  have hM : MPTensor.SameMPV₂Pos M S.toTensor := by
    have hGauge : MPTensor.GaugeEquiv S.toTensor M :=
      ⟨MPSTensor.globalGaugeOfBlocks X, fun i ↦ by simpa using hEq i⟩
    exact fun N _ σ ↦ (hGauge.sameMPV N σ).symm
  obtain ⟨W, -, -⟩ := exists_bntProjectorSelection_positiveLength_of_sameMPV₂Pos_isSAL
    M S hM hWeight hnonNil hSpan hSAL
  exact ⟨hWeight, nonempty_orthogonalCommutingSectorFamily_of_isSAL _
    (bntSectorProjection W.hC W.hρ W.hη W.hR)
    (bntSectorProjection_isOrthogonal W.hC W.hρ W.hη W.hR)
    (bntSectorProjection_mul_eq_zero W.hC W.hρ W.hη W.hR)
    (commonWeightAbsorbedBasis_isInjective S hWeight hSpan)
    (bntSectorProjection_twoSided_physicalSlice_commonWeightAbsorbedBasis
      S hWeight W.hC W.hρ W.hη W.hR)
    (commonWeightAbsorbedBasis_isSAL_of_sameMPV₂Pos
      M S rfl X hEq hM hWeight hnonNil hSpan hSAL hZCL)⟩

/-- **A simple tensor satisfying SAL and ZCL generates Gibbs states of a nearest-neighbor
commuting Hamiltonian.** The tensor `M` is given by its canonical form: the basis of normal
tensors `S.basis` with its weights and the block-diagonal gauge `X`. Simplicity is the
non-nilpotence of the physical-trace transfer of each basis tensor, and `hSpan` is the joint
one-letter span reached by blocking. The sectors of the form are the basis tensors, and its
natural multiplicities are their copy numbers.

Source: arXiv:1606.00608, Theorem 4.9, (ii) ⇒ (iii), lines 851--893, proved in Appendix C.2,
Case II, lines 1628--1797. -/
theorem hasGSNNCHForm_of_isSAL_of_isSourceZCL
    (M : MPOTensor d D) (S : MPSTensor.SectorDecomposition (Fin d × Fin d))
    (hTotal : S.totalDim = D)
    (X : (s : Fin S.totalCopies) → GL (Fin (S.flatDim s)) ℂ)
    (hEq : ∀ i : Fin d × Fin d,
      M i =
        cast (by rw [hTotal] :
            Matrix (Fin S.totalDim) (Fin S.totalDim) ℂ =
              Matrix (Fin D) (Fin D) ℂ)
          ((MPSTensor.globalGaugeOfBlocks X :
                Matrix (Fin S.totalDim) (Fin S.totalDim) ℂ) *
            S.toTensor i *
            (((MPSTensor.globalGaugeOfBlocks X)⁻¹ :
                GL (Fin S.totalDim) ℂ) :
              Matrix (Fin S.totalDim) (Fin S.totalDim) ℂ)))
    (hnonNil : ∀ j, ¬ IsNilpotent (physTraceTransfer (S.basis j)))
    (hSpan : MPSTensor.WordTupleSpanTop S.basis 1)
    (hSAL : IsSAL M) (hZCL : IsSourceZCL M) :
    HasGSNNCHForm M := by
  obtain ⟨hWeight, ⟨F⟩⟩ := exists_orthogonalCommutingSectorFamily_of_isSAL_of_isSourceZCL
    M S hTotal X hEq hnonNil hSpan hSAL hZCL
  subst D
  have hGauge : MPTensor.GaugeEquiv S.toTensor M :=
    ⟨MPSTensor.globalGaugeOfBlocks X, fun i ↦ by simpa using hEq i⟩
  exact hasGSNNCHForm_of_commonWeightAbsorbedBasis M S
    (fun N _ σ ↦ (hGauge.sameMPV N σ).symm) hWeight F

end MPOTensor
