/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.MPDO.Fusion.BNTFusionTensorClause
public import TNLean.MPS.MPDO.Vertical.MatchedSectors
import TNLean.MPS.CanonicalForm.BNTPresentation.Characterization
import TNLean.MPS.MPDO.Coefficients.BlockedProductSpectrum
import TNLean.MPS.MPDO.Fusion.VerticalProductFusionDecomposition
import TNLean.MPS.MPDO.Vertical.ReversibleChannels
import TNLean.MPS.CanonicalForm.NormalBlocks.NormalTensorDichotomy
import TNLean.MPS.MPDO.Vertical.VerticalCanonicalForm

/-!
# Renormalization fixed points of matrix product density operators

This file proves the equivalence of the three conditions of arXiv:1606.00608, Theorem 4.14, for a
tensor `M` in canonical form which generates density operators:

1. `M` is a renormalization fixed point: trace-preserving completely positive maps exchange its
   one-site and two-site physical operators;
2. the operators of the normal tensors `M_α` of a vertical canonical decomposition multiply with
   coefficients `tr χ_{αβγ}^L` for positive diagonal matrices `χ_{αβγ}`, and the traces of the
   multiplicity matrices satisfy the idempotent law;
3. the products `M_α M_β` are reconstructed from the `χ_{αβγ} ⊗ M_γ` by coisometries, and the same
   idempotent law holds.

All three are related through a fourth condition: vertical decompositions of one site and of two
blocked sites are *matched* (`CPSVVerticalDecomposition.Matched`).

* A matching gives the two channels: discard the multiplicity space of a sector, conjugate by the
  unitary of the matching, and prepare the multiplicity matrix of the matched sector.
* Under (1) the two channels induce mutually inverse maps between the sector algebras, hence a
  matching.
* Under (2) the two-site vertical tensor generates a combination of the vectors of the `M_γ`, so
  each of its normal tensors is equivalent to some `M_γ`, and positivity makes the gauge unitary.
* A matching gives the fusion identities (3), and (3) implies (2).

**Local fix (Figure-11 fixed-pair support and coisometry):** A fixed pair may have empty active
support, and the retained-row fusion map is a coisometry. Documented in
`docs/paper-gaps/cpsv16_figure11_per_pair_support.tex` and
`docs/paper-gaps/cpsv16_figure11_fusion_coisometry.tex`.

## Main results

* `MPOTensor.isRFPViaTS_iff_matched`: renormalization fixed points and matched decompositions.
* `MPOTensor.isRFPViaTS_iff_hasBNTAlgebraTensorClause`: Theorem 4.14, (i) ⟺ (ii).
* `MPOTensor.isRFPViaTS_iff_hasBNTFusionTensorClause`: Theorem 4.14, (i) ⟺ (iii).

## References

* [Cirac--Perez-Garcia--Schuch--Verstraete 2017] arXiv:1606.00608, Theorem 4.14, lines 972--993,
  and Appendix C.4, lines 1929--2085
-/

@[expose] public section

open scoped Matrix BigOperators ComplexOrder
open Filter MPTensor MPSTensor

namespace MPOTensor

variable {d D : ℕ} {M : MPOTensor d D}

/-- The one-site physical operators are the combinations of the letters of the vertical tensor. -/
theorem physClose1_eq_sum_verticalTensor {α : Type*} (M : MPTensor (α × α) (Fin D))
    (X : Matrix (Fin D) (Fin D) ℂ) : physClose1 M X = ∑ v, X v.2 v.1 • verticalTensor M v := by
  ext i j
  simp [physClose1_apply, Matrix.trace, Matrix.mul_apply, Matrix.sum_apply, Fintype.sum_prod_type,
    verticalTensor, mul_comm]

/-- Matched vertical decompositions of one site and of two blocked sites give a renormalization
fixed point.

Source: arXiv:1606.00608, Appendix C.4, lines 2065--2085. -/
theorem CPSVVerticalDecomposition.Matched.isRFPViaTS {D₁ : CPSVVerticalDecomposition M}
    {D₂ : CPSVVerticalDecomposition (M.blockOp 2)} (h : D₁.Matched D₂) : IsRFPViaTS M := by
  obtain ⟨T, hT, hTM⟩ := h.exists_isChannel fun ⟨i⟩ ↦ ⟨fun _ ↦ i⟩
  obtain ⟨S, hS, hSM⟩ := h.symm.exists_isChannel fun ⟨i⟩ ↦ ⟨i 0⟩
  let e := finTwoArrowEquiv (Fin d)
  have hphys : ∀ X, Matrix.equivReindexMap e (physClose1 (M.blockOp 2) X) = physClose2 M X :=
    physClose1_blockOp_two_reindex M
  refine ⟨S ∘ₗ Matrix.equivReindexMap e.symm, Matrix.equivReindexMap e ∘ₗ T,
    isChannel_comp (Matrix.equivReindexMap_isChannel e.symm) hS,
    isChannel_comp hT (Matrix.equivReindexMap_isChannel e), fun X ↦ ?_, fun X ↦ ?_⟩
  · have hX : Matrix.equivReindexMap e.symm (physClose2 M X) = physClose1 (M.blockOp 2) X := by
      rw [← hphys]
      exact (Matrix.reindexLinearEquiv ℂ ℂ e e).symm_apply_apply _
    simp only [LinearMap.comp_apply, hX, physClose1_eq_sum_verticalTensor, map_sum, map_smul, hSM]
  · rw [LinearMap.comp_apply, ← hphys]
    simp only [physClose1_eq_sum_verticalTensor M, physClose1_eq_sum_verticalTensor (M.blockOp 2),
      map_sum, map_smul, hTM]

/-- **Renormalization fixed points have matched decompositions.** If `M` is a renormalization fixed
point, then every vertical decomposition of one site is matched with every vertical decomposition of
two blocked sites.

Source: arXiv:1606.00608, Appendix C.4, lines 1955--2010. -/
theorem IsRFPViaTS.matched (h : IsRFPViaTS M) (D₁ : CPSVVerticalDecomposition M)
    (D₂ : CPSVVerticalDecomposition (M.blockOp 2)) : D₁.Matched D₂ := by
  obtain ⟨S, T, hS, hT, hSM, hTM⟩ := h
  let e := finTwoArrowEquiv (Fin d)
  have hletter : ∀ {α : Type} (N : MPTensor (α × α) (Fin D)) (v : Fin D × Fin D),
      physClose1 N (Matrix.single v.2 v.1 1) = verticalTensor N v := fun N v ↦ by
    ext i j
    simp [physClose1_apply, verticalTensor, Matrix.trace_mul_single]
  have hphys : ∀ X, Matrix.equivReindexMap e.symm (physClose2 M X) = physClose1 (M.blockOp 2) X :=
    fun X ↦ by
      rw [← physClose1_blockOp_two_reindex M]
      exact (Matrix.reindexLinearEquiv ℂ ℂ e e).symm_apply_apply (physClose1 (M.blockOp 2) X)
  refine D₁.matched_of_isChannel D₂ (T := Matrix.equivReindexMap e.symm ∘ₗ T)
    (S := S ∘ₗ Matrix.equivReindexMap e) (isChannel_comp hT (Matrix.equivReindexMap_isChannel _))
    (isChannel_comp (Matrix.equivReindexMap_isChannel _) hS) (fun v ↦ ?_) fun v ↦ ?_
  · rw [LinearMap.comp_apply, ← hletter, hTM, hphys, hletter]
  · rw [LinearMap.comp_apply, ← hletter, ← hletter, ← hSM]
    exact congrArg S (physClose1_blockOp_two_reindex M _)

/-- Tensors intertwined by a unitary have the same matrix product vectors. -/
theorem sameMPV_of_unitary_intertwiner {β : Type*} {m n : ℕ} {A : MPTensor β (Fin m)}
    {B : MPTensor β (Fin n)} {U : Matrix (Fin n) (Fin m) ℂ} (hU : U * Uᴴ = 1) (hU' : Uᴴ * U = 1)
    (hint : ∀ v, B v * U = U * A v) : SameMPV A B := fun N σ ↦ by
  rw [mpv, mpv, coeff, coeff, ← Matrix.mul_one (Kraus.evalWord B _), ← hU, ← Matrix.mul_assoc,
    Kraus.evalWord_intertwine _ _ U hint, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU',
    Matrix.one_mul]

/-- **The algebra clause gives a matching.** Suppose the operators of the normal tensors of a
vertical decomposition of `M` satisfy the conditions of Theorem 4.14(ii). Then the decomposition is
matched with every vertical decomposition of two blocked sites.

Source: arXiv:1606.00608, Appendix C.4, lines 2046--2064. -/
theorem BNTAlgebraTensorClause.matched (H : BNTAlgebraTensorClause M)
    (D₂ : CPSVVerticalDecomposition (M.blockOp 2)) (hC : MPTensor.IsCanonicalForm M)
    (hM : IsMPDO M) : H.toCPSVVerticalDecomposition.Matched D₂ := by
  classical
  let D₁ := H.toCPSVVerticalDecomposition
  let χ := H.algebraClause.positiveChi.chi
  have hprod : ∀ L, 0 < L → ∀ α β, mpo (D₁.tensor α) L * mpo (D₁.tensor β) L =
      ∑ γ, χ.tracePowerCoeff α β γ L • mpo (D₁.tensor γ) L := fun L hL α β ↦ by
    have h := H.algebraClause.sameLengthProduct L hL α β
    simp only [H.algebraClause.positiveChi.tracePower L hL] at h
    exact h
  let P : SectorDecomposition (Fin D × Fin D) :=
    { basisCount := D₂.labelCount
      basisDim := D₂.bondDim
      basis := D₂.tensor
      sectors :=
        { copies := D₂.multiplicity
          copies_pos := D₂.multiplicity_pos
          weight := D₂.weight
          weight_ne_zero := fun k q ↦ (D₂.weight_pos k q).ne' } }
  -- Each two-site normal tensor is equivalent to a one-site normal tensor.
  have hexists : ∀ k, ∃ γ, MPVBlockPhaseEquiv (D₂.tensor k) (D₁.tensor γ) :=
    SectorDecomposition.exists_mpvBlockPhaseEquiv_of_mpvState_eq_sum (P := P)
      D₂.isBasisOfNormalTensors.blocks_normal D₂.isBasisOfNormalTensors.blocks_not_gaugePhaseEquiv
      D₁.isBasisOfNormalTensors.blocks_normal D₁.isBasisOfNormalTensors.blocks_not_gaugePhaseEquiv
      ((eventually_gt_atTop 0).mono fun N hN ↦ ⟨D₁.productCoeff χ N, PiLp.ext fun σ ↦ by
        have h := D₁.mpv_verticalTensor_blockOp_two hprod hN σ
        rw [D₂.mpv_verticalTensor hN] at h
        simpa [P.mpvState_toTensor_eq_sum_coeff, P, SectorDecomposition.coeff,
          SectorWeightData.coeff] using h⟩)
  choose g hg using hexists
  -- The gauges are unitary, by positivity.
  have hunit : ∀ k, ∃ U : Matrix (Fin (D₁.bondDim (g k))) (Fin (D₂.bondDim k)) ℂ,
      U * Uᴴ = 1 ∧ Uᴴ * U = 1 ∧ ∀ v, D₁.tensor (g k) v * U = U * D₂.tensor k v := fun k ↦
    (D₂.isVerticalCompression_tensor k).exists_unitary (isCanonicalForm_blockOp hC 2 two_pos)
      (hM.blockOp 2 two_pos) (D₂.isBasisOfNormalTensors.blocks_normal k)
      (D₁.isBasisOfNormalTensors.blocks_normal (g k)) (hg k)
      (((D₁.isVerticalCompression_tensor (g k)).isSlicePositive hM).blockOp 2)
  have hmpv : ∀ k, SameMPV (D₂.tensor k) (D₁.tensor (g k)) := fun k ↦ by
    obtain ⟨U, hU, hU', hint⟩ := hunit k
    exact sameMPV_of_unitary_intertwiner hU hU' hint
  have hinj : Function.Injective g := fun k l hkl ↦ by
    by_contra hne
    obtain ⟨hdim, h⟩ := MPVBlockPhaseEquiv.dim_eq_and_gaugePhaseEquiv_of_isNormalTensor
      (D₂.isBasisOfNormalTensors.blocks_normal k) (D₂.isBasisOfNormalTensors.blocks_normal l)
      ((hg k).trans (hkl ▸ (hg l).symm))
    exact D₂.isBasisOfNormalTensors.blocks_not_gaugePhaseEquiv k l hne hdim h
  obtain ⟨htr, hzero⟩ := D₁.productCoeff_of_matched D₂ H.algebraClause.positiveChi.posEntries
    hprod hinj hmpv
  have hidem : ∀ γ, D₁.productCoeff χ 1 γ = ∑ q, D₁.weight γ q := fun γ ↦ by
    rw [D₁.productCoeff_eq_sum]
    simp only [pow_one]
    exact (H.algebraClause.idempotent_coefficient_form_ofChi γ).symm
  have hsurj : Function.Surjective g := fun γ ↦ by
    by_contra hγ
    have : Nonempty (Fin (D₁.multiplicity γ)) := ⟨⟨0, D₁.multiplicity_pos γ⟩⟩
    exact (Finset.sum_pos (fun q _ ↦ D₁.weight_pos γ q) Finset.univ_nonempty).ne'
      ((hidem γ).symm.trans (hzero γ hγ))
  exact CPSVVerticalDecomposition.Matched.symm
    ⟨Equiv.ofBijective g ⟨hinj, hsurj⟩, fun k ↦ ⟨hunit k, (hidem (g k)).symm.trans (htr k)⟩⟩

/-- **A matching gives the fusion clause.** Matched vertical decompositions of one site and of two
blocked sites give the conditions of Theorem 4.14(iii) for the given decomposition of one site.

Source: arXiv:1606.00608, Appendix C.4, lines 2009--2045. -/
theorem CPSVVerticalDecomposition.Matched.exists_bntFusionTensorClause
    {D₁ : CPSVVerticalDecomposition M} {D₂ : CPSVVerticalDecomposition (M.blockOp 2)}
    (h : D₁.Matched D₂) (hC : MPTensor.IsCanonicalForm M) (hM : IsMPDO M) :
    ∃ H : BNTFusionTensorClause M, H.toCPSVVerticalDecomposition = D₁ := by
  obtain ⟨χ, U, hχ, hU, hfusion⟩ := D₁.exists_positiveFusionDecomposition D₂ hC hM h
  let Fam : BNTFusionCoisometryFamily (Fin D₁.labelCount) D :=
    { bondDim := D₁.bondDim
      tensor := D₁.tensor
      chi := χ
      posEntries := hχ
      fusionCoisometry := U
      coisometry := hU
      reconstruction := fun α β i j ↦ hfusion α β (i, j) }
  obtain ⟨g, hg⟩ := h.symm
  have htr := (D₁.productCoeff_of_matched D₂ hχ Fam.mpo_mul_mpo_eq_sum g.injective fun k ↦ by
    obtain ⟨V, hV, hV', hint⟩ := (hg k).1
    exact sameMPV_of_unitary_intertwiner hV hV' hint).1
  refine ⟨⟨D₁, χ, hχ, U, hU, fun α β i j ↦ hfusion α β (i, j), fun γ ↦ ?_⟩, rfl⟩
  obtain ⟨k, rfl⟩ := g.surjective γ
  have h := (hg k).2.trans (htr k).symm
  rw [D₁.productCoeff_eq_sum] at h
  simp only [pow_one] at h
  exact h

/-- **Theorem 4.14 of arXiv:1606.00608 in terms of matchings.** Let `M` be in canonical form and
generate density operators. Then `M` is a renormalization fixed point if and only if given vertical
decompositions of one site and of two blocked sites are matched. -/
theorem isRFPViaTS_iff_matched (D₁ : CPSVVerticalDecomposition M)
    (D₂ : CPSVVerticalDecomposition (M.blockOp 2)) : IsRFPViaTS M ↔ D₁.Matched D₂ :=
  ⟨fun h ↦ h.matched D₁ D₂, fun h ↦ h.isRFPViaTS⟩

/-- **Theorem 4.14, (i) ⟹ (iii).** A renormalization fixed point in canonical form which generates
density operators has positive fusion coisometries for the normal tensors of a vertical
decomposition, satisfying the idempotent law.

Source: arXiv:1606.00608, Theorem 4.14, lines 972--993, and Appendix C.4, lines 1955--2045. -/
theorem IsRFPViaTS.hasBNTFusionTensorClause (h : IsRFPViaTS M) (hC : MPTensor.IsCanonicalForm M)
    (hM : IsMPDO M) : HasBNTFusionTensorClause M := by
  obtain ⟨D₁⟩ := verticalCF_of_canonicalForm hC hM
  obtain ⟨D₂⟩ := verticalCF_of_canonicalForm (isCanonicalForm_blockOp hC 2 two_pos)
    (hM.blockOp 2 two_pos)
  obtain ⟨H, -⟩ := (h.matched D₁ D₂).exists_bntFusionTensorClause hC hM
  exact ⟨H⟩

/-- **Theorem 4.14, (ii) ⟹ (i).** The algebra clause for a tensor in canonical form which generates
density operators implies the renormalization fixed-point condition.

Source: arXiv:1606.00608, Theorem 4.14, lines 972--993, and Appendix C.4, lines 2046--2085. -/
theorem HasBNTAlgebraTensorClause.isRFPViaTS (h : HasBNTAlgebraTensorClause M)
    (hC : MPTensor.IsCanonicalForm M) (hM : IsMPDO M) : IsRFPViaTS M := by
  obtain ⟨H⟩ := h
  obtain ⟨D₂⟩ := verticalCF_of_canonicalForm (isCanonicalForm_blockOp hC 2 two_pos)
    (hM.blockOp 2 two_pos)
  exact (H.matched D₂ hC hM).isRFPViaTS

/-- **Theorem 4.14, (i) ⟺ (iii).** For a tensor in canonical form which generates density operators,
the renormalization fixed-point condition is equivalent to the fusion clause.

Source: arXiv:1606.00608, Theorem 4.14, lines 972--993. -/
theorem isRFPViaTS_iff_hasBNTFusionTensorClause (hC : MPTensor.IsCanonicalForm M)
    (hM : IsMPDO M) : IsRFPViaTS M ↔ HasBNTFusionTensorClause M :=
  ⟨fun h ↦ h.hasBNTFusionTensorClause hC hM,
    fun h ↦ h.to_hasBNTAlgebraTensorClause.isRFPViaTS hC hM⟩

/-- **Theorem 4.14, (i) ⟺ (ii).** For a tensor in canonical form which generates density operators,
the renormalization fixed-point condition is equivalent to the algebra clause.

Source: arXiv:1606.00608, Theorem 4.14, lines 972--993. -/
theorem isRFPViaTS_iff_hasBNTAlgebraTensorClause (hC : MPTensor.IsCanonicalForm M)
    (hM : IsMPDO M) : IsRFPViaTS M ↔ HasBNTAlgebraTensorClause M :=
  ⟨fun h ↦ (h.hasBNTFusionTensorClause hC hM).to_hasBNTAlgebraTensorClause,
    fun h ↦ h.isRFPViaTS hC hM⟩

end MPOTensor
