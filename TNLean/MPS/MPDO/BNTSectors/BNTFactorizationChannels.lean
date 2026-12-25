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

/-- If conjugation by an isometry sends one family of matrices to another after relabelling the
indices of both, then some channel sends the first family to the second. -/
private theorem exists_isChannel_of_reindex {ι a b a' b' : Type*}
    [Fintype a] [Fintype b] [DecidableEq b] [Fintype a'] [Fintype b']
    (eS : a ≃ b) (eT : a' ≃ b') {V : Matrix b' b ℂ} (hV : Vᴴ * V = 1)
    {A : ι → Matrix a a ℂ} {A' : ι → Matrix a' a' ℂ}
    (h : ∀ X, singleKrausMap V (Matrix.reindex eS eS (A X)) = Matrix.reindex eT eT (A' X)) :
    ∃ T : Matrix a a ℂ →ₗ[ℂ] Matrix a' a' ℂ, IsChannel T ∧ ∀ X, T (A X) = A' X := by
  classical
  refine ⟨Matrix.equivReindexMap eT.symm ∘ₗ singleKrausMap V ∘ₗ Matrix.equivReindexMap eS,
    isChannel_comp (isChannel_comp (Matrix.equivReindexMap_isChannel eS)
      (singleKrausMap_isChannel V hV)) (Matrix.equivReindexMap_isChannel eT.symm), fun X ↦ ?_⟩
  change Matrix.reindex eT.symm eT.symm
    (singleKrausMap V (Matrix.reindex eS eS (A X))) = A' X
  rw [h]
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
  obtain ⟨P₁, hP₁, hP₁A⟩ := exists_isChannel_of_reindex
    (finTwoArrowEquiv _) (finTwoArrowEquiv _) F.physicalCoordinateMatrixTwo_isometry
    (A := physClose1 (K.blockOp 2)) (A' := physClose1 (F.sectorCoordinateTensor.blockOp 2))
    fun X ↦ by
      rw [physClose1_blockOp_two_reindex, physClose1_blockOp_two_reindex,
        F.physicalCoordinateMatrixTwo_physClose2]
  obtain ⟨Q₁, hQ₁, hQ₁A⟩ := exists_isChannel_of_reindex
    (finTwoArrowEquiv _) (finTwoArrowEquiv _) (V := F.physicalCoordinateMatrixTwoᴴ)
    (by simpa using F.physicalCoordinateMatrixTwo_coisometry)
    (A := physClose1 (F.sectorCoordinateTensor.blockOp 2)) (A' := physClose1 (K.blockOp 2))
    fun X ↦ by
      rw [physClose1_blockOp_two_reindex, physClose1_blockOp_two_reindex,
        F.physicalCoordinateMatrixTwo_conjTranspose_physClose2]
  obtain ⟨P₂, hP₂, hP₂A⟩ := exists_isChannel_of_reindex
    (blockOpTwoPairEquiv _) (blockOpTwoPairEquiv _) F.physicalCoordinateMatrixFour_isometry
    (A := physClose2 (K.blockOp 2)) (A' := physClose2 (F.sectorCoordinateTensor.blockOp 2))
    fun X ↦ by
      rw [physClose2_blockOp_two_reindex, physClose2_blockOp_two_reindex,
        F.physicalCoordinateMatrixFour_physClose4]
  obtain ⟨Q₂, hQ₂, hQ₂A⟩ := exists_isChannel_of_reindex
    (blockOpTwoPairEquiv _) (blockOpTwoPairEquiv _) (V := F.physicalCoordinateMatrixFourᴴ)
    (by simpa using F.physicalCoordinateMatrixFour_coisometry)
    (A := physClose2 (F.sectorCoordinateTensor.blockOp 2)) (A' := physClose2 (K.blockOp 2))
    fun X ↦ by
      rw [physClose2_blockOp_two_reindex, physClose2_blockOp_two_reindex,
        F.physicalCoordinateMatrixFour_conjTranspose_physClose4]
  exact ⟨Q₁ ∘ₗ sectorS ∘ₗ P₂, Q₂ ∘ₗ sectorT ∘ₗ P₁,
    isChannel_comp (isChannel_comp hP₂ hSectorS) hQ₁,
    isChannel_comp (isChannel_comp hP₁ hSectorT) hQ₂,
    fun X ↦ by simp only [LinearMap.comp_apply, hP₂A, hSectorSClose, hQ₁A],
    fun X ↦ by simp only [LinearMap.comp_apply, hP₁A, hSectorTClose, hQ₂A]⟩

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
