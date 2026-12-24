/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Operator.Product.BlockOp
public import TNLean.MPS.CanonicalForm.SimpleMPO.BNTLayerOrthogonality
public import TNLean.MPS.CanonicalForm.SimpleMPO.CommonWeightAbsorption
public import TNLean.MPS.Operator.PhysicalSector.NeighboringPreparation
public import TNLean.MPS.Tensor.Gauge.WordTupleGauge
import TNLean.MPS.MPDO.BNTSectors.BNTChannelComposition
import TNLean.MPS.Operator.PhysicalSector.PhysicalSectorCoordinateTransport
import TNLean.MPS.Operator.PhysicalSector.PhysicalSectorBlockedRFP
import QICLean.Algebra.Hermitian.OrthogonalProjection

/-!
# Blocked renormalization channels from representative trace factorizations

This file combines the one-factorization channel construction of
Proposition C.7 with the projector-controlled assembly across the outer
basis-of-normal-tensors sectors.  Given a neighboring trace factorization for
every common-weight absorbed representative, the two-site blocking of the
complete tensor is a renormalization fixed point via trace-preserving
completely positive maps.  The outer supports are constructed here rather
than assumed, so the hypotheses are exactly the per-representative
factorization data together with the standing layer orthogonality and
one-site spanning conditions.

## References

* [Cirac--Perez-Garcia--Schuch--Verstraete 2017] arXiv:1606.00608,
  Definition 4.1, lines 645--659; Appendix C.2, Proposition C.7, lines 1510--1563;
  Proposition `prop2to5`, lines 1810--1817; the closing proof at lines 1821--1825;
  and the weight commonization at lines 1646--1665

**Local fix (zero-weight quotient):** the refinement channel uses the completed zero-weight
preparation branch. Documented in
`docs/paper-gaps/cpgsv17_mpdo_zero_weight_preparation_completion.tex`. Applies to
`PhysicalSectorFactorization.NeighboringTraceFactorization.blockTwo_isRFPViaTS`,
`blockTwo_isRFPViaTS_of_bntLayerOrthogonal_of_physicalSectorFactorization_of_commonWeight`,
`blockTwo_isRFPViaTS_of_bntLayerOrthogonal_of_oneSectorFactorization_of_commonWeight`.

**Local fix (cyclic implication labels):** Appendix lines 1822--1824 assign the wrong conditions
to the four propositions used in the closing proof. The one-factorization construction follows
Proposition C.7 and the twice-applied channel observation at lines 1821--1825. Documented in
`docs/paper-gaps/cpgsv17_mpdo_theorem_4_9_implication_label.tex`. Applies to
`PhysicalSectorFactorization.NeighboringTraceFactorization.blockTwo_isRFPViaTS`,
`blockTwo_isRFPViaTS_of_bntLayerOrthogonal_of_physicalSectorFactorization_of_commonWeight`,
`blockTwo_isRFPViaTS_of_bntLayerOrthogonal_of_oneSectorFactorization_of_commonWeight`.

**Scope restriction (supplied factorizations):** the neighboring trace factorizations (either a
single `PhysicalSectorFactorization` for `blockTwo_isRFPViaTS`, or one per common-weight absorbed
BNT representative for the assembled theorems) are assumed here. The printed route to Proposition
`prop2to5` obtains them from saturation of the area law and zero correlation length through
Proposition `prop2to3`, but that representativewise assertion is false under the complete standing
hypotheses. Thus these theorems prove the conditional channel construction but do not prove
Proposition `prop2to5`. Independently, the trace-norm counterexample excludes every asserted
two-to-three channel under the complete standing hypotheses and therefore refutes the unrestricted
conclusion of `prop2to5`. See
<https://sirui-lu.com/QICLean/paper-gaps/cpgsv17_pf_rank_one.pdf> and
<https://sirui-lu.com/TNLean/paper-gaps/cpsv16_prop_c15_blocking_channel_false.pdf>. Applies to
`PhysicalSectorFactorization.NeighboringTraceFactorization.blockTwo_isRFPViaTS`,
`blockTwo_isRFPViaTS_of_bntLayerOrthogonal_of_physicalSectorFactorization_of_commonWeight`,
`blockTwo_isRFPViaTS_of_bntLayerOrthogonal_of_oneSectorFactorization_of_commonWeight`.
-/

@[expose] public section

open scoped Matrix ComplexOrder

namespace MPOTensor

namespace PhysicalSectorFactorization

variable {d D : ℕ} {K : MPOTensor d D} {F : PhysicalSectorFactorization K}

/-- Transport a channel through a change of blocked physical coordinates:
relabel the source index along `eS`, conjugate by `V`, then relabel the target
index back along `eT`. -/
private noncomputable def blockTransportMap {a b a' b' : Type*}
    [Fintype b] [Fintype b'] (eS : a ≃ b) (eT : a' ≃ b') (V : Matrix b' b ℂ) :
    Matrix a a ℂ →ₗ[ℂ] Matrix a' a' ℂ :=
  Matrix.equivReindexMap eT.symm ∘ₗ singleKrausMap V ∘ₗ
    Matrix.equivReindexMap eS

/-- A coordinate transport by an isometry is trace-preserving completely
positive. -/
private theorem blockTransportMap_isChannel {a b a' b' : Type*}
    [Fintype a] [Fintype b] [DecidableEq b]
    [Fintype a'] [Fintype b']
    (eS : a ≃ b) (eT : a' ≃ b') (V : Matrix b' b ℂ) (hV : Vᴴ * V = 1) :
    IsChannel (blockTransportMap eS eT V) := by
  classical
  exact isChannel_comp
    (isChannel_comp (Matrix.equivReindexMap_isChannel eS)
      (singleKrausMap_isChannel V hV))
    (Matrix.equivReindexMap_isChannel eT.symm)

private noncomputable def physicalBlockOneMap
    (F : PhysicalSectorFactorization K) :=
  blockTransportMap (finTwoArrowEquiv (Fin d))
    (finTwoArrowEquiv (Fin (Fintype.card (SectorSiteIndex F))))
    F.physicalCoordinateMatrixTwo

private noncomputable def physicalBlockOneInverseMap
    (F : PhysicalSectorFactorization K) :=
  blockTransportMap (finTwoArrowEquiv (Fin (Fintype.card (SectorSiteIndex F))))
    (finTwoArrowEquiv (Fin d)) F.physicalCoordinateMatrixTwoᴴ

private noncomputable def physicalBlockTwoMap
    (F : PhysicalSectorFactorization K) :=
  blockTransportMap (blockOpTwoPairEquiv (Fin d))
    (blockOpTwoPairEquiv (Fin (Fintype.card (SectorSiteIndex F))))
    F.physicalCoordinateMatrixFour

private noncomputable def physicalBlockTwoInverseMap
    (F : PhysicalSectorFactorization K) :=
  blockTransportMap (blockOpTwoPairEquiv (Fin (Fintype.card (SectorSiteIndex F))))
    (blockOpTwoPairEquiv (Fin d)) F.physicalCoordinateMatrixFourᴴ

private theorem physicalBlockOneMap_isChannel
    (F : PhysicalSectorFactorization K) :
    IsChannel (physicalBlockOneMap F) :=
  blockTransportMap_isChannel (finTwoArrowEquiv (Fin d))
    (finTwoArrowEquiv (Fin (Fintype.card (SectorSiteIndex F))))
    F.physicalCoordinateMatrixTwo F.physicalCoordinateMatrixTwo_isometry

private theorem physicalBlockOneInverseMap_isChannel
    (F : PhysicalSectorFactorization K) :
    IsChannel (physicalBlockOneInverseMap F) :=
  blockTransportMap_isChannel
    (finTwoArrowEquiv (Fin (Fintype.card (SectorSiteIndex F))))
    (finTwoArrowEquiv (Fin d)) F.physicalCoordinateMatrixTwoᴴ
    (by simpa using F.physicalCoordinateMatrixTwo_coisometry)

private theorem physicalBlockTwoMap_isChannel
    (F : PhysicalSectorFactorization K) :
    IsChannel (physicalBlockTwoMap F) :=
  blockTransportMap_isChannel (blockOpTwoPairEquiv (Fin d))
    (blockOpTwoPairEquiv (Fin (Fintype.card (SectorSiteIndex F))))
    F.physicalCoordinateMatrixFour F.physicalCoordinateMatrixFour_isometry

private theorem physicalBlockTwoInverseMap_isChannel
    (F : PhysicalSectorFactorization K) :
    IsChannel (physicalBlockTwoInverseMap F) :=
  blockTransportMap_isChannel
    (blockOpTwoPairEquiv (Fin (Fintype.card (SectorSiteIndex F))))
    (blockOpTwoPairEquiv (Fin d)) F.physicalCoordinateMatrixFourᴴ
    (by simpa using F.physicalCoordinateMatrixFour_coisometry)

private theorem physicalBlockOneMap_closure
    (F : PhysicalSectorFactorization K) (X : Matrix (Fin D) (Fin D) ℂ) :
    physicalBlockOneMap F (physClose1 (K.blockOp 2) X) =
      physClose1 (F.sectorCoordinateTensor.blockOp 2) X := by
  change Matrix.reindex
      (finTwoArrowEquiv (Fin (Fintype.card (SectorSiteIndex F)))).symm
      (finTwoArrowEquiv (Fin (Fintype.card (SectorSiteIndex F)))).symm
      (singleKrausMap F.physicalCoordinateMatrixTwo
        (Matrix.reindex (finTwoArrowEquiv (Fin d)) (finTwoArrowEquiv (Fin d))
          (physClose1 (K.blockOp 2) X))) = _
  rw [physClose1_blockOp_two_reindex K X]
  rw [F.physicalCoordinateMatrixTwo_physClose2]
  rw [← physClose1_blockOp_two_reindex F.sectorCoordinateTensor X]
  ext σ τ
  simp

private theorem physicalBlockOneInverseMap_closure
    (F : PhysicalSectorFactorization K) (X : Matrix (Fin D) (Fin D) ℂ) :
    physicalBlockOneInverseMap F
        (physClose1 (F.sectorCoordinateTensor.blockOp 2) X) =
      physClose1 (K.blockOp 2) X := by
  change Matrix.reindex (finTwoArrowEquiv (Fin d)).symm (finTwoArrowEquiv (Fin d)).symm
      (singleKrausMap F.physicalCoordinateMatrixTwoᴴ
        (Matrix.reindex
          (finTwoArrowEquiv (Fin (Fintype.card (SectorSiteIndex F))))
          (finTwoArrowEquiv (Fin (Fintype.card (SectorSiteIndex F))))
          (physClose1 (F.sectorCoordinateTensor.blockOp 2) X))) = _
  rw [physClose1_blockOp_two_reindex F.sectorCoordinateTensor X]
  rw [F.physicalCoordinateMatrixTwo_conjTranspose_physClose2]
  rw [← physClose1_blockOp_two_reindex K X]
  ext σ τ
  simp

private theorem physicalBlockTwoMap_closure
    (F : PhysicalSectorFactorization K) (X : Matrix (Fin D) (Fin D) ℂ) :
    physicalBlockTwoMap F (physClose2 (K.blockOp 2) X) =
      physClose2 (F.sectorCoordinateTensor.blockOp 2) X := by
  change Matrix.reindex
      (blockOpTwoPairEquiv (Fin (Fintype.card (SectorSiteIndex F)))).symm
      (blockOpTwoPairEquiv (Fin (Fintype.card (SectorSiteIndex F)))).symm
      (singleKrausMap F.physicalCoordinateMatrixFour
        (Matrix.reindex (blockOpTwoPairEquiv (Fin d)) (blockOpTwoPairEquiv (Fin d))
          (physClose2 (K.blockOp 2) X))) = _
  rw [physClose2_blockOp_two_reindex K X]
  rw [F.physicalCoordinateMatrixFour_physClose4]
  rw [← physClose2_blockOp_two_reindex F.sectorCoordinateTensor X]
  ext σ τ
  simp

private theorem physicalBlockTwoInverseMap_closure
    (F : PhysicalSectorFactorization K) (X : Matrix (Fin D) (Fin D) ℂ) :
    physicalBlockTwoInverseMap F
        (physClose2 (F.sectorCoordinateTensor.blockOp 2) X) =
      physClose2 (K.blockOp 2) X := by
  change Matrix.reindex (blockOpTwoPairEquiv (Fin d)).symm (blockOpTwoPairEquiv (Fin d)).symm
      (singleKrausMap F.physicalCoordinateMatrixFourᴴ
        (Matrix.reindex
          (blockOpTwoPairEquiv (Fin (Fintype.card (SectorSiteIndex F))))
          (blockOpTwoPairEquiv (Fin (Fintype.card (SectorSiteIndex F))))
          (physClose2 (F.sectorCoordinateTensor.blockOp 2) X))) = _
  rw [physClose2_blockOp_two_reindex F.sectorCoordinateTensor X]
  rw [F.physicalCoordinateMatrixFour_conjTranspose_physClose4]
  rw [← physClose2_blockOp_two_reindex K X]
  ext σ τ
  simp

/-- The original two-site blocked tensor is a renormalization fixed point.
The channels are transported from the sector-coordinate channels through the
physical isometry of Proposition C.7.

Source: arXiv:1606.00608, Definition 4.1, lines 645--659; Proposition C.7,
lines 1510--1563; and the twice-applied channel observation at lines
1821--1825. -/
theorem NeighboringTraceFactorization.blockTwo_isRFPViaTS
    (H : NeighboringTraceFactorization F) : IsRFPViaTS (K.blockOp 2) := by
  rcases H.blockOp_two_sectorCoordinateTensor_isRFPViaTS with
    ⟨sectorS, sectorT, hSectorS, hSectorT, hSectorSClose, hSectorTClose⟩
  let rawS := F.physicalBlockOneInverseMap ∘ₗ sectorS ∘ₗ F.physicalBlockTwoMap
  let rawT := F.physicalBlockTwoInverseMap ∘ₗ sectorT ∘ₗ F.physicalBlockOneMap
  refine ⟨rawS, rawT, ?_, ?_, ?_, ?_⟩
  · exact isChannel_comp
      (isChannel_comp F.physicalBlockTwoMap_isChannel hSectorS)
      F.physicalBlockOneInverseMap_isChannel
  · exact isChannel_comp
      (isChannel_comp F.physicalBlockOneMap_isChannel hSectorT)
      F.physicalBlockTwoInverseMap_isChannel
  · intro X
    change F.physicalBlockOneInverseMap
      (sectorS (F.physicalBlockTwoMap (physClose2 (K.blockOp 2) X))) = _
    rw [F.physicalBlockTwoMap_closure, hSectorSClose,
      F.physicalBlockOneInverseMap_closure]
  · intro X
    change F.physicalBlockTwoInverseMap
      (sectorT (F.physicalBlockOneMap (physClose1 (K.blockOp 2) X))) = _
    rw [F.physicalBlockOneMap_closure, hSectorTClose,
      F.physicalBlockTwoInverseMap_closure]

end PhysicalSectorFactorization

namespace PhysicalSectorFactorization.NeighboringTraceFactorization

variable {d D : ℕ} {K : MPOTensor d D}

/-- A physical-sector factorization with a single sector and a positive
semidefinite neighboring operator of unit trace has a neighboring trace
factorization with both coefficient families identically one.

This packages the coarsest sector labeling: after merging all labels into
one, the rank-one trace condition reduces to unit normalization of the sole
neighboring operator.

Source: arXiv:1606.00608, Appendix C.2, lines 1389--1403. -/
noncomputable def ofOneSector (F : PhysicalSectorFactorization K)
    (hOne : F.sectorCount = 1)
    (hPos : ∀ k h, (F.neighboringOperator k h).PosSemidef)
    (hTrace : ∀ k h, (F.neighboringOperator k h).trace = 1) :
    NeighboringTraceFactorization F where
  neighboringOperator_pos := hPos
  a := fun _ ↦ 1
  b := fun _ ↦ 1
  trace_neighboringOperator := by
    intro k h
    rw [hTrace k h]
    norm_num
  sum_mul := by simp [hOne]

end PhysicalSectorFactorization.NeighboringTraceFactorization

variable {d : ℕ}

/-- An exact canonical BNT reconstruction with copy-independent absorbed
weights is, after two-site blocking, a renormalization fixed point via
trace-preserving completely positive maps, whenever every absorbed
representative carries a physical-sector factorization with a neighboring
trace factorization and the absorbed layers satisfy the unstarred
orthogonality identities.

The proof first constructs the pairwise orthogonal two-sided outer physical
supports, realizing the projection onto each local subspace at source lines
1815--1816, and then assembles the per-representative channels across those
supports.  The per-representative channels are supplied by the
one-factorization construction of Proposition C.7 together with the
twice-applied channel observation at lines 1821--1825.

Source: arXiv:1606.00608, Appendix C.2, Proposition `prop2to5`, lines
1810--1817; the closing proof at lines 1821--1825; and the weight
commonization at lines 1646--1665. -/
theorem blockTwo_isRFPViaTS_of_bntLayerOrthogonal_of_physicalSectorFactorization_of_commonWeight
    (S : MPSTensor.SectorDecomposition (Fin d × Fin d))
    (hWeight : ∀ (j : Fin S.basisCount) (q q' : Fin (S.copies j)),
      S.weight j q = S.weight j q')
    (M : MPOTensor d S.totalDim)
    (G : GL (Fin S.totalDim) ℂ)
    (hG : ∀ i, M i =
      (G : Matrix (Fin S.totalDim) (Fin S.totalDim) ℂ) * S.toTensor i *
        (↑(G⁻¹) : Matrix (Fin S.totalDim) (Fin S.totalDim) ℂ))
    (hSpan : MPSTensor.WordTupleSpanTop S.basis 1)
    (hLayer : IsBNTLayerOrthogonal
      (fun s ↦ S.commonWeightAbsorbedBasis hWeight s))
    (F : (s : Fin S.basisCount) → PhysicalSectorFactorization
      (S.commonWeightAbsorbedBasis hWeight s))
    (hTrace : ∀ s,
      PhysicalSectorFactorization.NeighboringTraceFactorization (F s)) :
    IsRFPViaTS (M.blockOp 2) := by
  obtain ⟨P, hProj, hOrth, hSupport⟩ :=
    exists_pairwise_orthogonal_twoSided_physicalSupport_commonWeightAbsorbedBasis
      S hWeight hSpan F
      (fun s k h ↦ (hTrace s).neighboringOperator_pos k h) hLayer
  exact blockTwo_isRFPViaTS_of_commonWeightAbsorbedBNTChannels_of_orthogonalSupports
    S hWeight M G hG P hProj hOrth hSupport
    (fun s ↦ (hTrace s).blockTwo_isRFPViaTS)

/-- The coarsened single-sector special case: if every absorbed
representative carries a physical-sector factorization with one sector whose
sole neighboring operator is positive semidefinite of unit trace, then the
two-site blocking of the complete tensor is a renormalization fixed point
via trace-preserving completely positive maps.

This is the extreme case of sector coarsening, in which all outer-pair
labels of each representative are merged into one; the explicit
active-spanning tensor realizes exactly this situation after merging its
four selected sectors.

Source: arXiv:1606.00608, Appendix C.2, Proposition `prop2to5`, lines
1810--1817, and lines 1389--1403. -/
theorem blockTwo_isRFPViaTS_of_bntLayerOrthogonal_of_oneSectorFactorization_of_commonWeight
    (S : MPSTensor.SectorDecomposition (Fin d × Fin d))
    (hWeight : ∀ (j : Fin S.basisCount) (q q' : Fin (S.copies j)),
      S.weight j q = S.weight j q')
    (M : MPOTensor d S.totalDim)
    (G : GL (Fin S.totalDim) ℂ)
    (hG : ∀ i, M i =
      (G : Matrix (Fin S.totalDim) (Fin S.totalDim) ℂ) * S.toTensor i *
        (↑(G⁻¹) : Matrix (Fin S.totalDim) (Fin S.totalDim) ℂ))
    (hSpan : MPSTensor.WordTupleSpanTop S.basis 1)
    (hLayer : IsBNTLayerOrthogonal
      (fun s ↦ S.commonWeightAbsorbedBasis hWeight s))
    (F : (s : Fin S.basisCount) → PhysicalSectorFactorization
      (S.commonWeightAbsorbedBasis hWeight s))
    (hOne : ∀ s, (F s).sectorCount = 1)
    (hPos : ∀ s k h, ((F s).neighboringOperator k h).PosSemidef)
    (hUnit : ∀ s k h, ((F s).neighboringOperator k h).trace = 1) :
    IsRFPViaTS (M.blockOp 2) :=
  blockTwo_isRFPViaTS_of_bntLayerOrthogonal_of_physicalSectorFactorization_of_commonWeight
    S hWeight M G hG hSpan hLayer F
    (fun s ↦ .ofOneSector (F s) (hOne s) (hPos s) (hUnit s))

end MPOTensor
