/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.FundamentalTheorem.PhysicalSupport.GSNNCHOrthogonalSectors
public import TNLean.MPS.Operator.DensityOperator.AreaLaw
public import TNLean.MPS.Operator.DensityOperator.ZCL
public import TNLean.MPS.Operator.Periodic.FirstSite
public import TNLean.MPS.Tensor.DirectSum.BlockGauge
public import TNLean.MPS.Tensor.Gauge.WordTupleGauge
import TNLean.MPS.MPDO.Entropy.LocalOrthogonalSumAreaLaw
import TNLean.MPS.MPDO.CyclicActiveSector.CyclicActiveMarkovDecomposition
import TNLean.MPS.MPDO.BNTSectors.BNTSectorAnalyticProperties
import TNLean.MPS.MPDO.BNTSectors.BNTSectorCommutingFamily
import TNLean.MPS.CanonicalForm.SimpleMPO.BNTProjectorSelection
import TNLean.MPS.CanonicalForm.SimpleMPO.PhysicalSupportRestriction
import TNLean.MPS.CanonicalForm.SimpleMPO.SimpleTensor
import TNLean.MPS.MPDO.BNTSectors.GSNNCHSectorFamily
import TNLean.MPS.Tensor.Gauge.JointOneSiteSpan

/-!
# Saturated area law for orthogonal commuting sectors

This file supplies the local-support implication from orthogonally supported
commuting bond products to the entropy decomposition for a finite direct sum, and
concludes that a simple tensor in GSNNCH form with zero correlation length
saturates the area law
(`MPOTensor.isSAL_of_hasGSNNCHForm_of_isSourceZCL`). With the converse this is the equivalence of
conditions (ii) and (iii) of Theorem 4.9 (`MPOTensor.isSAL_iff_hasGSNNCHForm_of_isSourceZCL`).

## References

* Cirac--Perez-Garcia--Schuch--Verstraete, arXiv:1606.00608,
  Definition 4.8, lines 838--850, and Appendix C.2, Proposition `prop4to2`,
  lines 1801--1808.
-/

@[expose] public section

open scoped Matrix BigOperators ComplexOrder Kronecker
open ManyBody

namespace MPOTensor

variable {d D g : ℕ} {dim : Fin g → ℕ}

/-- The first-site action is the two-site operator `P ⊗ 1` placed on the first two sites. -/
private theorem firstSiteMatrix_eq_placeAlong (P : Matrix (Fin d) (Fin d) ℂ) (n : ℕ) (hn : 0 < n) :
    firstSiteMatrix P n =
      placeAlong (X := fun _ ↦ Fin d) (ringWindow (by omega : 2 ≤ n + 1) (0 : Fin (n + 1)))
        (Matrix.reindex (finTwoArrowEquiv (Fin d)).symm (finTwoArrowEquiv (Fin d)).symm
          (P ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ))) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn.ne'
  ext σ τ
  have h0 : ringWindow (by omega : 2 ≤ m + 1 + 1) (0 : Fin (m + 1 + 1)) 0 = 0 := by
    ext; simp [ringWindow]
  have h1 : ringWindow (by omega : 2 ≤ m + 1 + 1) (0 : Fin (m + 1 + 1)) 1 = Fin.succ 0 := by
    ext; simp [ringWindow]
  have htail : σ ∘ Fin.succ = τ ∘ Fin.succ ↔ σ (Fin.succ 0) = τ (Fin.succ 0) ∧
      ∀ v, (∀ u, ringWindow (by omega : 2 ≤ m + 1 + 1) (0 : Fin (m + 1 + 1)) u ≠ v) →
        σ v = τ v := by
    simp only [Fin.forall_fin_two, h0, h1, funext_iff, Function.comp_apply]
    refine ⟨fun h ↦ ⟨h 0, fun v hv ↦ ?_⟩, fun h j ↦ ?_⟩
    · obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hv.1.symm
      exact h j
    · rcases eq_or_ne j 0 with rfl | hj
      · exact h.1
      · exact h.2 _ ⟨(Fin.succ_ne_zero j).symm, fun hj' ↦ hj (Fin.succ_injective _ hj').symm⟩
  rw [placeAlong_apply]
  simp only [firstSiteMatrix, htail, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
    finTwoArrowEquiv_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
  split_ifs <;> simp_all

/-- The operators of a commuting sector family are supported on the sector projections of the first
site.

Source: arXiv:1606.00608, Definition 4.8, lines 838--850, and equation `ApprhoNComm`,
lines 1641--1665. -/
theorem OrthogonalCommutingSectorFamily.firstSiteMatrix_mul_mpo
    {K : (s : Fin g) → MPOTensor d (dim s)} (F : OrthogonalCommutingSectorFamily K) (s : Fin g)
    (n : ℕ) (hn : 0 < n) :
    firstSiteMatrix (F.projection s) n * mpo (K s) (n + 1) = mpo (K s) (n + 1) := by
  have hB : Matrix.reindex (finTwoArrowEquiv (Fin d)).symm (finTwoArrowEquiv (Fin d)).symm
      (F.projection s ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) * (F.bondData s).bond =
        (F.bondData s).bond := by
    rw [← F.bond_supported s, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    congr 2
    simp only [twoSiteSectorProjection, Matrix.reindex_apply, Matrix.submatrix_mul_equiv,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, (F.projection_isOrthogonal s).2]
  obtain ⟨c, _, hreal⟩ := F.realizes_mpo s (n + 1) (by omega)
  rw [hreal, Matrix.mul_smul, CommutingBond.product, List.ofFn_succ, List.prod_cons,
    ← Matrix.mul_assoc, CommutingBond.bondAt, firstSiteMatrix_eq_placeAlong _ n hn,
    ← placeAlong_mul, hB]

/-- **Orthogonal commuting sectors with zero correlation length saturate the area law.** The
operators of `M` are sums, with positive weights that may depend on the length, of the operators of
injective tensors with zero correlation length, each of which is proportional to a product of
commuting bonds supported on its own one-site sector.

Source: arXiv:1606.00608, equation `ApprhoNComm`, lines 1641--1665, and Appendix C.2, Proposition
`prop4to2`, lines 1801--1808.

**Scope restriction (sectorwise hypotheses):** The printed proposition omits the sectorwise zero
correlation length used by its proof; here it is assumed, together with one-site injectivity. For
the blocks of a simple tensor in GSNNCH form with zero correlation length it is derived in
`MPOTensor.isSAL_of_hasGSNNCHForm_of_isSourceZCL`. See
`docs/paper-gaps/cpsv16_commuting_form_to_sal.tex`. -/
theorem isSAL_of_orthogonalCommutingSectorFamily_of_isSourceZCL [Nonempty (Fin g)]
    (M : MPOTensor d D) (K : (s : Fin g) → MPOTensor d (dim s))
    (F : OrthogonalCommutingSectorFamily K)
    (hM : ∀ N, 0 < N → ∃ w : Fin g → ℝ, (∀ s, 0 < w s) ∧
      mpo M N = ∑ s, (w s : ℂ) • mpo (K s) N)
    (hK : ∀ s, Kraus.IsInjective (K s)) (hZCL : ∀ s, IsSourceZCL (K s)) :
    IsSAL M := by
  have hSAL (s : Fin g) : IsSAL (K s) :=
    CommutingForm.isSAL_of_isSourceZCL (hK s) ⟨F.bondData s, F.realizes_mpo s⟩ (hZCL s)
  exact (isSAL_iff_of_localOrthogonalSum M K F.projection F.projection_isOrthogonal
    F.projection_orthogonal hM F.firstSiteMatrix_mul_mpo (fun s ↦ (hSAL s).choose)
    fun s ↦ (hSAL s).choose_spec.1).mpr hSAL

/-- **A simple matrix product density operator tensor in GSNNCH form with zero correlation length
saturates the area law.** The tensor `M` is given by its canonical form: the basis of normal
tensors `S.basis` with its weights and the block-diagonal gauge `X`. Simplicity is the
non-nilpotence of the physical-trace transfer of each basis tensor, and `hSpan` is the joint
one-letter span reached by blocking. The GSNNCH form of Definition 4.8 may use sectors unrelated to
the blocks and depending on the length; the form at length four provides, for every block, a
commuting bond that realizes it at all lengths.

Source: arXiv:1606.00608, Theorem 4.9, (iii) ⇒ (ii), lines 851--893, and Appendix C.2, Proposition
`prop4to2`, lines 1801--1808.

**Local fix (zero correlation length):** Proposition `prop4to2` does not repeat the ZCL hypothesis
of Theorem 4.9(iii), which its proof uses through Proposition `4to2`. See
`docs/paper-gaps/cpsv16_commuting_form_to_sal.tex`. -/
theorem isSAL_of_hasGSNNCHForm_of_isSourceZCL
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
    (hMPDO : IsMPDO M) (hZCL : IsSourceZCL M) (hform : HasGSNNCHForm M) :
    IsSAL M := by
  subst D
  have hWeight := weight_copy_independent_of_isSourceZCL S rfl X hEq hZCL hnonNil
  have hM : MPTensor.SameMPV₂Pos M S.toTensor := by
    have hGauge : MPTensor.GaugeEquiv S.toTensor M :=
      ⟨MPSTensor.globalGaugeOfBlocks X, fun i ↦ by simpa using hEq i⟩
    exact fun N _ σ ↦ (hGauge.sameMPV N σ).symm
  have : Nonempty (Fin S.basisCount) := by
    by_contra hempty
    rw [not_nonempty_iff] at hempty
    exact hZCL.bondDim_ne_zero
      (Finset.sum_eq_zero fun i _ ↦ isEmptyElim (finSigmaFinEquiv.symm i).1)
  have hKspan : MPSTensor.WordTupleSpanTop (fun s ↦ S.commonWeightAbsorbedBasis hWeight s) 1 := by
    have h := MPSTensor.wordTupleSpanTop_one_of_mul_mul hSpan
      (L := fun s ↦ S.commonWeight hWeight s • 1) (L' := fun s ↦ (S.commonWeight hWeight s)⁻¹ • 1)
      (R := fun _ ↦ 1) (R' := fun _ ↦ 1)
      (fun s ↦ by
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          mul_inv_cancel₀ (S.commonWeight_ne_zero hWeight s), one_smul, Matrix.one_mul])
      (fun s ↦ Matrix.one_mul _)
    convert h using 1
    funext s i
    simp [MPSTensor.SectorDecomposition.commonWeightAbsorbedBasis]
  have hsum (N : ℕ) (hN : 0 < N) := mpo_eq_sum_copies_smul_commonWeightAbsorbedBasis
    M S hM hWeight hN
  obtain ⟨-, ⟨F⟩⟩ := isMPDO_and_nonempty_orthogonalCommutingSectorFamily M
    (fun s ↦ S.commonWeightAbsorbedBasis hWeight s) S.copies S.copies_pos hsum hKspan hMPDO
    (hform 4 (by decide))
  exact isSAL_of_orthogonalCommutingSectorFamily_of_isSourceZCL M _ F
    (fun N hN ↦ ⟨fun s ↦ S.copies s, fun s ↦ Nat.cast_pos.mpr (S.copies_pos s),
      by simpa using hsum N hN⟩)
    (fun s ↦ commonWeightAbsorbedBasis_isInjective S hWeight hSpan s)
    (fun s ↦ commonWeightAbsorbedBasis_isSourceZCL M S rfl X hEq hZCL hWeight s (hnonNil s))

/-- **Saturation of the area law is equivalent to the GSNNCH form for a simple matrix product
density operator tensor with zero correlation length.** The hypotheses on `M` are those of
`isSAL_of_hasGSNNCHForm_of_isSourceZCL`.

Source: arXiv:1606.00608, Theorem 4.9, (ii) ⇔ (iii), lines 851--893. -/
theorem isSAL_iff_hasGSNNCHForm_of_isSourceZCL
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
    (hMPDO : IsMPDO M) (hZCL : IsSourceZCL M) :
    IsSAL M ↔ HasGSNNCHForm M :=
  ⟨fun h ↦ hasGSNNCHForm_of_isSAL_of_isSourceZCL M S hTotal X hEq hnonNil hSpan h hZCL,
    isSAL_of_hasGSNNCHForm_of_isSourceZCL M S hTotal X hEq hnonNil hSpan hMPDO hZCL⟩

end MPOTensor
