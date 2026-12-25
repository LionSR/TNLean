/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.MPDO.Entropy.LocalOrthogonalSumAreaLaw
public import TNLean.MPS.Operator.Simple.SimpleLocalStructure
public import TNLean.MPS.CanonicalForm.SimpleMPO.BNTThreeSiteCollapse
public import TNLean.MPS.CanonicalForm.SimpleMPO.CommonWeightAbsorption
public import TNLean.MPS.Operator.DensityOperator.ZCL
public import TNLean.MPS.Tensor.DirectSum.BlockGauge
import TNLean.MPS.MPDO.BNTSectors.BNTSectorAnalyticProperties
import TNLean.MPS.CanonicalForm.SimpleMPO.PhysicalSupportRestriction
import TNLean.MPS.CanonicalForm.SimpleMPO.BNTProjectorSelection
import TNLean.MPS.MPDO.Entropy.SourceZCLMarginal

/-!
# Saturated area law for the BNT sectors

This file proves the sectorwise entropy argument in Appendix C.2 of
arXiv:1606.00608.  The normalized periodic state and each of its nonempty
contiguous marginals split into the mutually orthogonal BNT sectors with the
same strictly positive probabilities, so the saturated area law passes to every
sector by `MPOTensor.isSAL_iff_of_localOrthogonalSum`.

## References

* Cirac--Perez-Garcia--Schuch--Verstraete, arXiv:1606.00608,
  Appendix C.2, lines 1760--1780.
-/

@[expose] public section

open scoped Matrix BigOperators ComplexOrder

namespace MPOTensor

variable {d D : ℕ}

/-- Every absorbed BNT representative of a simple tensor satisfies the
saturated area law.

The BNT projections support the sectors on orthogonal subspaces of the first
site, so this is the forward implication of
`MPOTensor.isSAL_iff_of_localOrthogonalSum`.

**Source hypothesis (biCF):** the one-letter simultaneous span is precisely
the block-injective canonical-form assumption imposed at the start of Case II
in arXiv:1606.00608, line 1628.  It supplies the common left inverse used in
the source proof.  The relation with finite physical blocking is recorded in
`docs/paper-gaps/cpgsv17_bicf_block_separation.tex`.

Source: arXiv:1606.00608, Appendix C.2, lines 1748--1781. -/
theorem commonWeightAbsorbedBasis_isSAL_of_sameMPV₂Pos
    {D : ℕ} (M : MPOTensor d D)
    (S : MPSTensor.SectorDecomposition (Fin d × Fin d)) (hTotal : S.totalDim = D)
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
    (hM : MPTensor.SameMPV₂Pos M S.toTensor)
    (hWeight : ∀ (j : Fin S.basisCount) (q q' : Fin (S.copies j)),
      S.weight j q = S.weight j q')
    (hnonNil : ∀ j,
      ¬ IsNilpotent (physTraceTransfer (S.basis j)))
    (hSpan : MPSTensor.WordTupleSpanTop S.basis 1)
    (hSAL : IsSAL M) (hZCL : IsSourceZCL M)
    (s : Fin S.basisCount) :
    IsSAL (S.commonWeightAbsorbedBasis hWeight s) := by
  obtain ⟨W, -, -⟩ :=
    exists_bntProjectorSelection_positiveLength_of_sameMPV₂Pos_isSAL
      M S hM hWeight hnonNil hSpan hSAL
  have : Nonempty (Fin S.basisCount) := ⟨s⟩
  exact (isSAL_iff_of_localOrthogonalSum M (fun t ↦ S.commonWeightAbsorbedBasis hWeight t)
    (bntSectorProjection W.hC W.hρ W.hη W.hR)
    (bntSectorProjection_isOrthogonal W.hC W.hρ W.hη W.hR)
    (bntSectorProjection_mul_eq_zero W.hC W.hρ W.hη W.hR)
    (fun N hN ↦ ⟨fun t ↦ S.copies t, fun t ↦ Nat.cast_pos.mpr (S.copies_pos t),
      by simpa using mpo_eq_sum_copies_smul_commonWeightAbsorbedBasis M S hM hWeight hN⟩)
    (fun t n _ ↦ firstSiteMatrix_mul_mpo_of_ketLeftMul_eq _ _
      (ketLeftMul_bntSectorProjection_commonWeightAbsorbedBasis
        S hWeight W.hC W.hρ W.hη W.hR t) n)
    (commonWeightAbsorbedBasis_isMPDO_of_sameMPV₂Pos_isSAL M S hM hWeight hnonNil hSpan hSAL)
    fun t N hN ↦ (trace_mpo_commonWeightAbsorbedBasis_pos
      M S hTotal X hEq hM hZCL hWeight hnonNil hSpan hSAL t hN).ne').mp hSAL s

/-- Every common-weight-absorbed BNT representative inherits the four Case-II
properties available before the structural classification: one-site injectivity, positivity on
all positive chain lengths, saturation of the area law, and literal physical-trace idempotence.

The ambient SAL normalization makes its physical-trace transfer nonzero. Hence ambient literal
idempotence also supplies the scale-invariant relation needed by the existing sectorwise entropy
argument. The literal block equation itself is retained separately in the conclusion.

**Scope restriction (Case-II normality):** This theorem completes one-site injectivity, MPDO
positivity, SAL, and literal physical-trace idempotence for each absorbed BNT representative.
It does not assert `MPTensor.IsNormalTensor`: coefficient absorption rescales the transfer
spectral radius by the squared coefficient modulus, while the global canonical-form normalization
does not force every coefficient to have modulus one. The normal Case-I structural theorem
therefore remains unavailable sectorwise. This boundary is recorded in
<https://sirui-lu.com/QICLean/paper-gaps/cpgsv17_pf_rank_one.pdf>.

Source: arXiv:1606.00608, Appendix C.2, lines 1745--1782. -/
theorem commonWeightAbsorbedBasis_caseII_properties_of_literal_ZCL
    {D : ℕ} (M : MPOTensor d D)
    (S : MPSTensor.SectorDecomposition (Fin d × Fin d)) (hTotal : S.totalDim = D)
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
    (hWeight : ∀ (j : Fin S.basisCount) (q q' : Fin (S.copies j)),
      S.weight j q = S.weight j q')
    (hnonNil : ∀ j,
      ¬ IsNilpotent (physTraceTransfer (S.basis j)))
    (hSpan : MPSTensor.WordTupleSpanTop S.basis 1)
    (hSAL : IsSAL M)
    (hZCL_sq : physTraceTransfer M * physTraceTransfer M = physTraceTransfer M)
    (s : Fin S.basisCount) :
    Kraus.IsInjective (S.commonWeightAbsorbedBasis hWeight s) ∧
      IsMPDO (S.commonWeightAbsorbedBasis hWeight s) ∧
      IsSAL (S.commonWeightAbsorbedBasis hWeight s) ∧
      physTraceTransfer (S.commonWeightAbsorbedBasis hWeight s) *
          physTraceTransfer (S.commonWeightAbsorbedBasis hWeight s) =
        physTraceTransfer (S.commonWeightAbsorbedBasis hWeight s) := by
  subst D
  have hGauge : MPTensor.GaugeEquiv S.toTensor M := by
    refine ⟨MPSTensor.globalGaugeOfBlocks X, ?_⟩
    intro i
    simpa using hEq i
  have hM : MPTensor.SameMPV₂Pos M S.toTensor :=
    fun N _hN σ ↦ (hGauge.sameMPV N σ).symm
  have hSourceZCL : IsSourceZCL M :=
    hSAL.isSourceZCL_of_physTraceTransfer_sq hZCL_sq
  exact ⟨commonWeightAbsorbedBasis_isInjective S hWeight hSpan s,
    commonWeightAbsorbedBasis_isMPDO_of_sameMPV₂Pos_isSAL
      M S hM hWeight hnonNil hSpan hSAL s,
    commonWeightAbsorbedBasis_isSAL_of_sameMPV₂Pos
      M S rfl X hEq hM hWeight hnonNil hSpan hSAL hSourceZCL s,
    commonWeightAbsorbedBasis_physTraceTransfer_sq_of_literal_ZCL
      M S rfl X hEq hZCL_sq hWeight s⟩

end MPOTensor
