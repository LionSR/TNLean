/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.CanonicalForm.SimpleMPO.BNTLayerOrthogonality
public import TNLean.MPS.CanonicalForm.SimpleMPO.CommonWeightAbsorption
public import TNLean.MPS.Operator.DensityOperator.AreaLaw
public import TNLean.MPS.Operator.PhysicalSector.NeighboringTraceFactorization
public import TNLean.MPS.Operator.Product.BlockOp
public import TNLean.MPS.Tensor.DirectSum.BlockGauge
public import TNLean.MPS.Tensor.Gauge.WordTupleGauge
import TNLean.MPS.CanonicalForm.SimpleMPO.BNTProjectorSelection
import TNLean.MPS.CanonicalForm.SimpleMPO.PhysicalSupportRestriction
import TNLean.MPS.CanonicalForm.SimpleMPO.SimpleTensor
import TNLean.MPS.MPDO.BNTSectors.BNTChannelComposition
import TNLean.MPS.MPDO.BNTSectors.BNTSectorAreaLaw
import TNLean.MPS.MPDO.Entropy.SourceZCLMarginal
import TNLean.MPS.MPDO.PhysicalSector.BlockedSectorChannels
import TNLean.MPS.Operator.PhysicalSector.InverseMapActiveSectorRecurrence

/-!
# Renormalization channels of simple tensors

Channels between the closures of the common-weight-absorbed representatives of a canonical sum
combine over the orthogonal supports of the sectors into channels for the whole tensor. If the trace
matrices of the representatives have rank one, this makes the two-site blocking a renormalization
fixed point (Proposition C.7). Saturation of the area law and idempotence of the physical-trace
transfer do not imply the rank-one property, and the two-site blocking need not be a fixed point;
but the blocking of `n ≥ 3` sites always is one.

## Main results

* `blockTwo_isRFPViaTS_of_bntLayerOrthogonal_of_physicalSectorFactorization_of_commonWeight`
* `MPOTensor.exists_isChannel_physCloseN_of_isSAL_of_physTraceTransfer_sq`: Proposition C.15 for
  chains of at least three sites.
* `MPOTensor.blockOp_isRFPViaTS_of_isSAL_of_physTraceTransfer_sq`: (ii) ⇒ (v) of Theorem 4.9 for
  blocks of at least three sites.

## References

* [Cirac--Perez-Garcia--Schuch--Verstraete 2017] arXiv:1606.00608,
  Definition 4.1, lines 645--659; Appendix C.2, Proposition C.7, lines 1510--1563;
  Proposition `prop2to5`, lines 1810--1817; the closing proof at lines 1821--1825;
  and the weight commonization at lines 1646--1665

**Local fix (cyclic implication labels):** Appendix lines 1822--1824 assign the wrong conditions
to the four propositions used in the closing proof. Documented in
`docs/paper-gaps/cpgsv17_mpdo_theorem_4_9_implication_label.tex`.

**Scope restriction (supplied factorizations):** the two theorems on two-site blockings assume a
rank-one factorization of the neighboring traces. The source obtains it from saturation of the area
law and zero correlation length through Proposition `prop2to3`, which is false. See
<https://sirui-lu.com/QICLean/paper-gaps/cpgsv17_pf_rank_one.pdf> and
`docs/paper-gaps/cpsv16_prop_c15_blocking_channel_false.tex`.
-/

@[expose] public section

open scoped Matrix ComplexOrder

namespace MPOTensor

namespace PhysicalSectorFactorization

variable {d D : ℕ} {K : MPOTensor d D} {F : PhysicalSectorFactorization K}

/-- If the neighboring operators of a physical-sector factorization of `K` have a rank-one trace
matrix, then the two-site blocking of `K` is a renormalization fixed point.

Source: arXiv:1606.00608, Definition 4.1, lines 645--659; Proposition C.7, lines 1510--1563; and
lines 1821--1825. -/
theorem NeighboringTraceFactorization.blockTwo_isRFPViaTS
    (H : NeighboringTraceFactorization F) : IsRFPViaTS (K.blockOp 2) :=
  (isRFPViaTS_blockOp_iff K 2).mpr
    ⟨H.exists_isChannel_physCloseN (by norm_num) le_rfl,
      H.exists_isChannel_physCloseN le_rfl (by norm_num)⟩

end PhysicalSectorFactorization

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
  exact (isRFPViaTS_blockOp_iff M 2).mpr
    ⟨exists_isChannel_physCloseN_of_orthogonalSupports S hWeight M G hG P hProj hOrth hSupport
        fun s ↦ (hTrace s).exists_isChannel_physCloseN (by norm_num) le_rfl,
      exists_isChannel_physCloseN_of_orthogonalSupports S hWeight M G hG P hProj hOrth hSupport
        fun s ↦ (hTrace s).exists_isChannel_physCloseN le_rfl (by norm_num)⟩

/-- **Corrected Proposition C.15.** Let `M` be a tensor in block-injective canonical form whose
basis tensors have non-nilpotent physical-trace transfer. If `M` saturates the area law and its
physical-trace transfer is idempotent, then some channel takes the closure of `m` sites to that of
`n` sites, for every virtual boundary and all `m, n ≥ 3`.

**Local fix (chain length):** The source claims this for `(m, n) = (2, 3)`, which is false.
Documented in `docs/paper-gaps/cpsv16_prop_c15_blocking_channel_false.tex`.

Source: arXiv:1606.00608, Appendix C.2, Proposition `prop2to5`, lines 1810--1825. -/
theorem exists_isChannel_physCloseN_of_isSAL_of_physTraceTransfer_sq {D : ℕ}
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
    (hSAL : IsSAL M) (hZCL : physTraceTransfer M * physTraceTransfer M = physTraceTransfer M)
    {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) :
    ∃ Φ : Matrix (Fin m → Fin d) (Fin m → Fin d) ℂ →ₗ[ℂ] Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ,
      IsChannel Φ ∧ ∀ Y, Φ (physCloseN M m Y) = physCloseN M n Y := by
  subst D
  have hWeight := weight_copy_independent_of_isSourceZCL S rfl X hEq
    (hSAL.isSourceZCL_of_physTraceTransfer_sq hZCL) hnonNil
  have hM : MPTensor.SameMPV₂Pos M S.toTensor := by
    have hGauge : MPTensor.GaugeEquiv S.toTensor M :=
      ⟨MPSTensor.globalGaugeOfBlocks X, fun i ↦ by simpa using hEq i⟩
    exact fun N _ σ ↦ (hGauge.sameMPV N σ).symm
  obtain ⟨W, -, -⟩ := exists_bntProjectorSelection_positiveLength_of_sameMPV₂Pos_isSAL
    M S hM hWeight hnonNil hSpan hSAL
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ m by omega)
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
  refine exists_isChannel_physCloseN_of_orthogonalSupports S hWeight M
    (MPSTensor.globalGaugeOfBlocks X) (fun i ↦ by simpa using hEq i)
    (bntSectorProjection W.hC W.hρ W.hη W.hR)
    (bntSectorProjection_isOrthogonal W.hC W.hρ W.hη W.hR)
    (bntSectorProjection_mul_eq_zero W.hC W.hρ W.hη W.hR)
    (bntSectorProjection_twoSided_physicalSlice_commonWeightAbsorbedBasis
      S hWeight W.hC W.hρ W.hη W.hR) fun s ↦ ?_
  obtain ⟨hinj, -, hsal, hsq⟩ := commonWeightAbsorbedBasis_caseII_properties_of_literal_ZCL
    M S rfl X hEq hWeight hnonNil hSpan hSAL hZCL s
  obtain ⟨F, hF⟩ := exists_positive_physicalSectorFactorization_of_isSAL _ hinj hsal
  exact F.exists_isChannel_physCloseN_of_physTraceTransfer_sq hF hsq hm hn

/-- **Corrected implication (ii) ⇒ (v) of Theorem 4.9.** Under the hypotheses of
`exists_isChannel_physCloseN_of_isSAL_of_physTraceTransfer_sq`, the blocked tensor `M^{[n]}` is a
renormalization fixed point for every `n ≥ 3`. The source claims this for `n = 2`.

Source: arXiv:1606.00608, Theorem 4.9, lines 851--893, and Appendix C.2, lines 1810--1825. -/
theorem blockOp_isRFPViaTS_of_isSAL_of_physTraceTransfer_sq {D : ℕ}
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
    (hSAL : IsSAL M) (hZCL : physTraceTransfer M * physTraceTransfer M = physTraceTransfer M)
    {n : ℕ} (hn : 3 ≤ n) : IsRFPViaTS (M.blockOp n) := by
  have h {k l : ℕ} := exists_isChannel_physCloseN_of_isSAL_of_physTraceTransfer_sq
    M S hTotal X hEq hnonNil hSpan hSAL hZCL (m := k) (n := l)
  exact (isRFPViaTS_blockOp_iff M n).mpr ⟨h (by omega) hn, h hn (by omega)⟩

end MPOTensor
