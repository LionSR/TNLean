/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.CanonicalForm.NormalBlocks.NormalTensorGauge
import TNLean.MPS.CanonicalForm.RenormalizationFixedPoint.StructuralFull
import TNLean.MPS.CanonicalForm.BNTPresentation.Refinement
import TNLean.MPS.CanonicalForm.RenormalizationFixedPoint.BNTDirectSumBasis
import TNLean.MPS.CanonicalForm.RenormalizationFixedPoint.ResidualIsometry

/-!
# Isometry characterization of normal renormalization fixed points

A spectrally normal tensor is a renormalization fixed point exactly when it has
the single-block isometry form from Appendix B of arXiv:1606.00608. The forward
implication first passes to its left-canonical, trace-preserving Perron
representative, uses the structural theorem there, and then returns through
gauge invariance. The reverse implication is the direct rank-one transfer-map
calculation.

The diagonal dressing in `IsIsometryCanonicalForm` is the documented
square-root correction to the source display: the decomposition uses
`Real.sqrt Λ`, while `Λ` itself is positive and trace-normalized.

## Blocks of a literal CPSV renormalization fixed point

This file proves the first source-facing part of arXiv:1606.00608, Corollary 3.12
(lines 583--590), using the observation in its proof at line 1303 that every
normal-tensor block of a renormalization fixed point is itself a
renormalization fixed point.
-/

open MPTensor

section

namespace MPSTensor

variable {d D : ℕ}

/-- **Normal-tensor RFP/isometry characterization**
(arXiv:1606.00608, Lemma `charact-NT-pure-RFP`, lines 1274--1301).

For a normal tensor, transfer-map idempotence is equivalent to isometry
canonical form. Normality itself forces positive bond dimension, so no
external bond-dimension or left-canonical hypothesis is required. The forward
implication obtains a left-canonical, trace-preserving Perron representative
from normality, carries idempotence and algebraic normality to that
representative, applies the Appendix B theorem, and carries the resulting
structure back. The reverse implication is
`isTransferIdempotent_of_isIsometryCanonicalForm`.

**Local fix (square-root diagonal):** the diagonal factor is `sqrt Λ`, with `Λ`
positive and trace-normalized, rather than the bare `Λ` in the source display.
This correction is documented in
`docs/paper-gaps/cpsv16_rfp_isometry_scope.tex`. -/
theorem _root_.MPTensor.IsNormalTensor.isTransferIdempotent_iff_isIsometryCanonicalForm
    {A : MPSTensor d D} (hNT : IsNormalTensor A) :
    IsTransferIdempotent A ↔ IsIsometryCanonicalForm A := by
  let : NeZero D := ⟨hNT.bondDim_ne_zero⟩
  constructor
  · intro hRFP
    obtain ⟨σ, _hσ, _hσfix, hLeft, hGauge, _hPrim, _hIrr⟩ := hNT.exists_tpGauge
    have hRFP' : IsTransferIdempotent (Kraus.tpGauge (ι := Fin d) (D := D) A σ) :=
      hGauge.isTransferIdempotent_iff.mp hRFP
    have hNormal' : Kraus.IsNormal (Kraus.tpGauge (ι := Fin d) (D := D) A σ) :=
      isNormal_of_gaugeEquiv hNT.isNormal hGauge
    have hIso' : IsIsometryCanonicalForm (Kraus.tpGauge (ι := Fin d) (D := D) A σ) :=
      isIsometryCanonicalForm_of_rfp_nt _ hNormal' hRFP' hLeft
    exact hGauge.isIsometryCanonicalForm_iff.mpr hIso'
  · exact isTransferIdempotent_of_isIsometryCanonicalForm A

end MPSTensor

end

section

open scoped Matrix BigOperators ENNReal Kraus TNOperatorSpace

namespace MPSTensor

variable {d D : ℕ} {A : MPSTensor d D}

/-- Transfer idempotence is preserved and reflected by exact reconstruction through a
coisometry.

If `A i = Uᴴ * B i * U` and `U * Uᴴ = 1`, then the transfer maps of `A` and `B` are
idempotent simultaneously. This is the retained-support cancellation used for the literal
canonical form in arXiv:1606.00608, lines 214--225 and Corollary 3.12. -/
theorem isTransferIdempotent_coisometry_reconstruction_iff
    {R : ℕ} (A : MPSTensor d D) (B : MPSTensor d R)
    (U : Matrix (Fin R) (Fin D) ℂ) (hU : U * Uᴴ = 1)
    (hReconstruct : ∀ i, A i = Uᴴ * B i * U) :
    IsTransferIdempotent A ↔ IsTransferIdempotent B := by
  have hTransfer : ∀ X,
      Kraus.transferMap A X = Uᴴ * Kraus.transferMap B (U * X * Uᴴ) * U := by
    intro X
    simp only [Kraus.transferMap_apply, hReconstruct, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]
    calc
      _ = ∑ i, Uᴴ * (B i * (U * X * Uᴴ) * (B i)ᴴ) * U := by
        apply Finset.sum_congr rfl
        intro i _
        simp only [Matrix.mul_assoc]
      _ = Uᴴ * (∑ i, B i * (U * X * Uᴴ) * (B i)ᴴ) * U := by
        symm
        rw [Matrix.mul_sum, Matrix.sum_mul]
  have hCancel : ∀ Y : Matrix (Fin R) (Fin R) ℂ,
      U * (Uᴴ * Y * U) * Uᴴ = Y := by
    intro Y
    calc
      U * (Uᴴ * Y * U) * Uᴴ = (U * Uᴴ) * Y * (U * Uᴴ) := by
        simp only [Matrix.mul_assoc]
      _ = Y := by rw [hU, Matrix.one_mul, Matrix.mul_one]
  constructor
  · intro hA
    change Kraus.transferMap B * Kraus.transferMap B = Kraus.transferMap B
    apply LinearMap.ext
    intro Y
    have hAY := LinearMap.congr_fun hA (Uᴴ * Y * U)
    simp only [mul_apply_eq_comp, hTransfer, hCancel] at hAY
    have h := congrArg (fun Z => U * Z * Uᴴ) hAY
    simpa only [mul_apply_eq_comp, hCancel] using h
  · intro hB
    change Kraus.transferMap A * Kraus.transferMap A = Kraus.transferMap A
    apply LinearMap.ext
    intro X
    have hBX := LinearMap.congr_fun hB (U * X * Uᴴ)
    simpa only [mul_apply_eq_comp, hTransfer, hCancel] using
      congrArg (fun Y => Uᴴ * Y * U) hBX

/-- A nonzero scalar multiple of a normal tensor can have idempotent transfer map only when
that scalar has norm one. In that case the original normal block is transfer-idempotent too.

The proof uses the spectral-radius-one Perron normalization in the definition of a normal
tensor (arXiv:1606.00608, lines 224--235) and the diagonal transfer-idempotence equation from
Corollary 3.12, lines 583--590. -/
theorem norm_eq_one_and_isTransferIdempotent_of_isNormalTensor_smul
    {R : ℕ} (A : MPSTensor d R) (hA : IsNormalTensor A)
    (c : ℂ) (hc : c ≠ 0)
    (hRFP : IsTransferIdempotent (fun i => c • A i)) :
    ‖c‖ = 1 ∧ IsTransferIdempotent A := by
  let : NeZero R := ⟨hA.bondDim_ne_zero⟩
  let E := Kraus.transferMap A
  let Eclm := (Module.End.toContinuousLinearMap (Matrix (Fin R) (Fin R) ℂ)) E
  let q := c * starRingEnd ℂ c
  have hq : q ≠ 0 := mul_ne_zero hc ((map_ne_zero (starRingEnd ℂ)).2 hc)
  have hMap : Kraus.transferMap (fun i => c • A i) = q • E := by
    apply LinearMap.ext
    intro X
    rw [transferMap_smul]
    rfl
  have hEclm_ne : Eclm ≠ 0 := by
    intro hzero
    have hrad := hA.spectral_radius_one
    change spectralRadius ℂ Eclm = 1 at hrad
    rw [hzero, spectralRadius_zero] at hrad
    exact zero_ne_one hrad
  have hqEclm_ne : q • Eclm ≠ 0 := smul_ne_zero hq hEclm_ne
  have hIdem : IsIdempotentElem (q • Eclm) := by
    have hEnd : IsIdempotentElem (Kraus.transferMap (fun i => c • A i)) := hRFP
    have hMapped := hEnd.map (Module.End.toContinuousLinearMap
      (Matrix (Fin R) (Fin R) ℂ))
    simpa only [hMap, map_smul, Eclm] using hMapped
  have hradScaled : spectralRadius ℂ (q • Eclm) = 1 :=
    IsIdempotentElem.spectralRadius_eq_one_of_ne_zero hIdem hqEclm_ne
  have hscale := spectralRadius_smul q Eclm
  rw [eNorm_eq_nnNorm] at hscale
  have hradE : spectralRadius ℂ Eclm = 1 := hA.spectral_radius_one
  have hqNormENN : (‖q‖₊ : ℝ≥0∞) = 1 := by
    calc
      (‖q‖₊ : ℝ≥0∞) =
          (‖q‖₊ : ℝ≥0∞) * spectralRadius ℂ Eclm := by
        rw [hradE, mul_one]
      _ = spectralRadius ℂ (q • Eclm) := hscale.symm
      _ = 1 := hradScaled
  have hqNormNN : ‖q‖₊ = 1 := ENNReal.coe_injective hqNormENN
  have hqNorm : ‖q‖ = 1 := congrArg Subtype.val hqNormNN
  have hcSq : ‖c‖ * ‖c‖ = 1 := by
    simpa only [q, norm_mul, RCLike.star_def, RCLike.norm_conj] using hqNorm
  have hcNorm : ‖c‖ = 1 := by
    nlinarith [norm_nonneg c]
  refine ⟨hcNorm, ?_⟩
  have hqOne : q = 1 := by
    simpa [q, RCLike.star_def, Complex.normSq_eq_norm_sq, hcNorm] using
      Complex.mul_conj c
  rw [IsTransferIdempotent, hMap, hqOne, one_smul] at hRFP
  exact hRFP

/-- Removing nonzero scalar factors from both legs preserves gauge-phase equivalence. -/
private theorem gaugePhaseEquiv_of_smul
    {D₁ D₂ : ℕ} {A : MPSTensor d D₁} {B : MPSTensor d D₂}
    {c e : ℂ} (hc : c ≠ 0) (he : e ≠ 0) (hdim : D₁ = D₂)
    (h : GaugePhaseEquiv
      (cast (congr_arg (MPSTensor d) hdim) (fun i => c • A i))
      (fun i => e • B i)) :
    GaugePhaseEquiv (cast (congr_arg (MPSTensor d) hdim) A) B := by
  subst D₂
  obtain ⟨X, ζ, hζ, hrel⟩ := h
  refine ⟨X, e⁻¹ * ζ * c, mul_ne_zero (mul_ne_zero (inv_ne_zero he) hζ) hc, ?_⟩
  intro i
  have hrel_i := hrel i
  simp only [cast_eq] at hrel_i ⊢
  calc
    B i = e⁻¹ • (e • B i) := by simp [he]
    _ = e⁻¹ • (ζ • ((X : Matrix (Fin D₁) (Fin D₁) ℂ) * (c • A i) *
          (↑(X⁻¹) : Matrix (Fin D₁) (Fin D₁) ℂ))) := by rw [hrel_i]
    _ = (e⁻¹ * ζ * c) • ((X : Matrix (Fin D₁) (Fin D₁) ℂ) * A i *
          (↑(X⁻¹) : Matrix (Fin D₁) (Fin D₁) ℂ)) := by
      simp only [smul_smul, Algebra.mul_smul_comm, Matrix.coe_units_inv,
        Algebra.smul_mul_assoc]
      rw [← mul_assoc]

section CanonicalFormData

open MPTensor.CanonicalFormData

/-- Every listed block of a literal CPSV canonical-form renormalization fixed point has
unit-modulus weight and is itself a renormalization fixed point.

This is the block consequence of arXiv:1606.00608, Corollary 3.12, lines 583--590,
with the proof observation at line 1303. -/
theorem _root_.MPTensor.CanonicalFormData.weight_norm_one_and_block_rfp
    (data : CanonicalFormData A) (hRFP : IsTransferIdempotent A)
    (k : Fin data.r) :
    ‖data.weights k‖ = 1 ∧ IsTransferIdempotent (data.blocks k) := by
  let : ∀ j : Fin data.r, NeZero (data.dim j) :=
    fun j => ⟨Nat.ne_of_gt (data.dim_pos j)⟩
  let scaledBlocks : (j : Fin data.r) → MPSTensor _ (data.dim j) :=
    fun j i => data.weights j • data.blocks j i
  have hRetained :
      IsTransferIdempotent (toTensorFromBlocks data.weights data.blocks) :=
    (isTransferIdempotent_coisometry_reconstruction_iff A
      (toTensorFromBlocks data.weights data.blocks)
      data.ambient_coisometry data.coisometric data.reconstruct).mp hRFP
  change IsTransferIdempotent (directSumTensor scaledBlocks) at hRetained
  have hScaledBlock :=
    isTransferIdempotent_block_of_isTransferIdempotent_directSum
      scaledBlocks hRetained k
  exact norm_eq_one_and_isTransferIdempotent_of_isNormalTensor_smul
    (data.blocks k) (data.blocks_normal k) (data.weights k) (data.weights_ne_zero k)
    hScaledBlock

section BNTRefinement

open MPTensor.CanonicalFormData.BNTRefinement

/-- Distinct phase-class representatives of a canonical-form fixed point
have zero mixed transfer maps. This is the cross-block equation of
arXiv:1606.00608, Theorem `charact-MPS`, lines 546--554, in transfer-map form. -/
theorem _root_.MPTensor.CanonicalFormData.BNTRefinement.representative_mixedMapLM_eq_zero
    {data : CanonicalFormData A} (ref : data.BNTRefinement)
    (hRFP : IsTransferIdempotent A) (j k : Fin data.phaseClasses.g) (hjk : j ≠ k) :
    Kraus.mixedMapLM (data.blocks (data.representativeIndex j))
      (data.blocks (data.representativeIndex k)) = 0 := by
  classical
  let repDim : Fin data.phaseClasses.g → ℕ :=
    fun j => data.dim (data.representativeIndex j)
  let B : (j : Fin data.phaseClasses.g) → MPSTensor d (repDim j) :=
    fun j => data.blocks (data.representativeIndex j)
  let μ : Fin data.phaseClasses.g → ℂ :=
    fun j => data.weights (data.representativeIndex j)
  let C : (j : Fin data.phaseClasses.g) → MPSTensor d (repDim j) :=
    fun j i => μ j • B j i
  let : ∀ k : Fin data.r, NeZero (data.dim k) :=
    fun k => ⟨Nat.ne_of_gt (data.dim_pos k)⟩
  let : ∀ j : Fin data.phaseClasses.g, NeZero (repDim j) :=
    fun j => ⟨Nat.ne_of_gt (data.dim_pos (data.representativeIndex j))⟩
  have hBlock : ∀ j, ‖μ j‖ = 1 ∧ IsTransferIdempotent (B j) := fun j =>
    data.weight_norm_one_and_block_rfp hRFP (data.representativeIndex j)
  have hμ : ∀ j, ‖μ j‖ = 1 := fun j => (hBlock j).1
  have hμne : ∀ j, μ j ≠ 0 := fun j => Complex.ne_zero_of_norm_eq_one (hμ j)
  let allScaled : (k : Fin data.r) → MPSTensor d (data.dim k) :=
    fun k i => data.weights k • data.blocks k i
  have hRetained : IsTransferIdempotent (directSumTensor allScaled) :=
    (isTransferIdempotent_coisometry_reconstruction_iff A
      (toTensorFromBlocks data.weights data.blocks)
      data.ambient_coisometry data.coisometric data.reconstruct).mp hRFP
  have hCRFP : IsTransferIdempotent (directSumTensor C) :=
    (isTransferIdempotent_directSumTensor_iff_pairwise_mixedMapLM_isIdempotentElem
      C).2 fun j k =>
        mixedMapLM_isIdempotentElem_of_isTransferIdempotent_directSum
          allScaled hRetained (data.representativeIndex j)
            (data.representativeIndex k)
  choose σ _hσ _hσfix hTP hGauge _hPrim hIrr using
    fun j => (ref.representativeNormal j).exists_tpGauge
  let P : (j : Fin data.phaseClasses.g) → MPSTensor d (repDim j) :=
    fun j i => μ j • Kraus.tpGauge (B j) (σ j) i
  have hGaugeC : ∀ j, GaugeEquiv (C j) (P j) := by
    intro j
    obtain ⟨G, hG⟩ := hGauge j
    refine ⟨G, fun i => ?_⟩
    simp only [C, P, B]
    rw [hG i]
    simp only [Matrix.smul_mul, Matrix.mul_smul]
  have hGaugeDirect : GaugeEquiv (directSumTensor C) (directSumTensor P) := by
    rw [← toTensorFromBlocks_one_eq_directSumTensor C,
      ← toTensorFromBlocks_one_eq_directSumTensor P]
    exact gaugeEquiv_toTensorFromBlocks_of_blockGauge (fun _ => 1) C P hGaugeC
  have hPRFP : IsTransferIdempotent (directSumTensor P) :=
    hGaugeDirect.isTransferIdempotent_iff.mp hCRFP
  have hPIrr : ∀ j, Kraus.IsIrreducibleFamily (P j) := fun j =>
    isIrreducibleFamily_smul (hμne j) _ (hIrr j)
  have hPLeft : ∀ j, IsLeftCanonical (P j) := fun j =>
    leftCanonical_smul_of_norm_one (μ j) (hμ j) _ (hTP j)
  have hPDistinct : BlocksNotGaugePhaseEquiv (α := Fin d) P := by
    intro j k hjk hdim hGPE
    apply ref.representativesNotEquiv j k hjk hdim
    apply gaugePhaseEquiv_of_gaugeEquiv_left_right_cast hdim (hGauge j) _ (hGauge k)
    exact gaugePhaseEquiv_of_smul (hμne j) (hμne k) hdim hGPE
  have hPZero : IsBNTLocallyOrthogonal P :=
    isBNTLocallyOrthogonal_of_isTransferIdempotent_directSum
      P hPIrr hPLeft hPDistinct hPRFP
  have hBZero : ∀ j k, j ≠ k → Kraus.mixedMapLM (B j) (B k) = 0 := by
    intro j k hne
    have hCZero : Kraus.mixedMapLM (C j) (C k) = 0 :=
      mixedMapLM_eq_zero_of_gaugePhaseEquiv
        (hGaugeC j).toGaugePhaseEquiv (hGaugeC k).toGaugePhaseEquiv (hPZero j k hne)
    rw [Kraus.mixedMapLM_smul] at hCZero
    exact (smul_eq_zero.mp hCZero).resolve_left
      (mul_ne_zero (hμne j) ((map_ne_zero (starRingEnd ℂ)).2 (hμne k)))
  exact hBZero j k hjk

set_option linter.style.longLine false in
/-- The chosen phase-class representatives of a literal CPSV canonical-form
renormalization fixed point have simultaneous square-root isometry canonical forms, and their
residual tensors satisfy the full joint residual-isometry equation.

Distinct representatives are separated by `representativesNotEquiv`; the idempotence of every
mixed pair is inherited from the retained direct sum. After independent trace-preserving Perron
gauges, the mixed spectral gap forces each off-diagonal map to vanish. The conclusion includes
the empty family.

The square-root diagonal follows TNLean's corrected convention for arXiv:1606.00608,
Corollary `III.cor3`, lines 583--590; see `IsIsometryCanonicalForm`. -/
theorem
    _root_.MPTensor.CanonicalFormData.BNTRefinement.exists_residualIsometryFamily_of_isTransferIdempotent
    {data : CanonicalFormData A} (ref : data.BNTRefinement)
    (hRFP : IsTransferIdempotent A) :
    ∃ (X : (j : Fin data.phaseClasses.g) →
        Matrix (Fin (data.dim (data.representativeIndex j)))
          (Fin (data.dim (data.representativeIndex j))) ℂ)
      (Λ : (j : Fin data.phaseClasses.g) →
        Fin (data.dim (data.representativeIndex j)) → ℝ)
      (U : (j : Fin data.phaseClasses.g) →
        MPSTensor d (data.dim (data.representativeIndex j))),
      (∀ j, (X j).det ≠ 0) ∧
      (∀ j k, 0 < Λ j k) ∧
      (∀ j, ∑ k, Λ j k = 1) ∧
      (∀ j i, data.blocks (data.representativeIndex j) i =
        X j * Matrix.diagonal (fun k => (Real.sqrt (Λ j k) : ℂ)) *
          U j i * (X j)⁻¹) ∧
      IsResidualIsometryFamily U :=
  exists_residualIsometryFamily_of_isIsometryCanonicalForm _
    (fun j ↦ (ref.representativeNormal j).isTransferIdempotent_iff_isIsometryCanonicalForm.mp
      (data.weight_norm_one_and_block_rfp hRFP (data.representativeIndex j)).2)
    (ref.representative_mixedMapLM_eq_zero hRFP)

private theorem mixedMapLM_copy_idempotent_iff {d D₁ D₂ D : ℕ}
    (A : MPSTensor d D) (hA : IsTransferIdempotent A) (hA_ne : Kraus.transferMap A ≠ 0)
    (h₁ : D = D₁) (h₂ : D = D₂) {c e : ℂ} (hc : ‖c‖ = 1) (he : ‖e‖ = 1) :
    IsIdempotentElem (Kraus.mixedMapLM
      (fun i ↦ c • cast (congrArg (MPSTensor d) h₁) A i)
      (fun i ↦ e • cast (congrArg (MPSTensor d) h₂) A i)) ↔ c = e := by
  subst D₁
  subst D₂
  simp only [cast_eq, Kraus.mixedMapLM_smul, Kraus.mixedMapLM_self]
  change IsIdempotentElem ((c * starRingEnd ℂ e) • Kraus.transferMap A) ↔ _
  have hcp : c * starRingEnd ℂ e ≠ 0 := mul_ne_zero (Complex.ne_zero_of_norm_eq_one hc)
    ((map_ne_zero (starRingEnd ℂ)).2 (Complex.ne_zero_of_norm_eq_one he))
  rw [isIdempotentElem_smul_transferMap_iff A hA hA_ne hcp]
  have hunit : e * starRingEnd ℂ e = 1 := by
    simpa [Complex.normSq_eq_norm_sq, he] using Complex.mul_conj e
  constructor
  · intro h
    exact mul_right_cancel₀ ((map_ne_zero (starRingEnd ℂ)).2 (Complex.ne_zero_of_norm_eq_one he))
      (h.trans hunit.symm)
  · rintro rfl
    exact hunit

private theorem mixedMapLM_copy_idempotent_of_eq_zero {d D₁ D₂ E₁ E₂ : ℕ}
    (A : MPSTensor d D₁) (B : MPSTensor d D₂) (h₁ : D₁ = E₁) (h₂ : D₂ = E₂)
    (c e : ℂ) (hAB : Kraus.mixedMapLM A B = 0) :
    IsIdempotentElem (Kraus.mixedMapLM
      (fun i ↦ c • cast (congrArg (MPSTensor d) h₁) A i)
      (fun i ↦ e • cast (congrArg (MPSTensor d) h₂) B i)) := by
  subst E₁
  subst E₂
  simp only [cast_eq, Kraus.mixedMapLM_smul, hAB, smul_zero]
  exact IsIdempotentElem.zero

private theorem transferMap_ne_zero_of_isNormalTensor {d D : ℕ}
    (A : MPSTensor d D) (hA : IsNormalTensor A) : Kraus.transferMap A ≠ 0 := by
  let : NeZero D := ⟨hA.bondDim_ne_zero⟩
  intro hzero
  have hr := hA.spectral_radius_one
  change spectralRadius ℂ
    (Module.End.toContinuousLinearMap (Matrix (Fin D) (Fin D) ℂ) (Kraus.transferMap A)) = 1 at hr
  rw [hzero, map_zero, spectralRadius_zero] at hr
  exact zero_ne_one hr

private theorem regrouped_isTransferIdempotent_iff (data : CanonicalFormData A)
    (ref : data.BNTRefinement) :
    IsTransferIdempotent A ↔
      IsTransferIdempotent
        (directSumTensor (fun k i ↦ data.weights k • ref.regroupedBlocks k i)) := by
  have hGauge : GaugeEquiv (toTensorFromBlocks data.weights ref.regroupedBlocks)
      (toTensorFromBlocks data.weights data.blocks) :=
    ⟨globalGaugeOfBlocks ref.listedGauge, ref.regroupLetterwise⟩
  exact (isTransferIdempotent_coisometry_reconstruction_iff A
    (toTensorFromBlocks data.weights data.blocks) data.ambient_coisometry
    data.coisometric data.reconstruct).trans hGauge.isTransferIdempotent_iff.symm

private theorem scaled_regrouped_eq (data : CanonicalFormData A) (ref : data.BNTRefinement)
    (k : Fin data.r) :
    (fun i ↦ data.weights k • ref.regroupedBlocks k i) =
      fun i ↦ (data.weights k * ref.copyPhase k) •
        cast (congrArg (MPSTensor d) (ref.copyDimEq k))
          (data.blocks (data.representativeIndex (data.classCopy k).1)) i := by
  rw [ref.regroupedBlocksEq k]
  exact funext fun _ ↦ (mul_smul ..).symm

-- The equality of phase classes can be transported without rewriting any dependent copy gauges.
private theorem mixedMapLM_regrouped_pair_idempotent_iff {E₁ E₂ D₁ D₂ : ℕ}
    {B : MPSTensor d D₁} {C : MPSTensor d D₂} (h₁ : D₁ = E₁) (h₂ : D₂ = E₂)
    (hd : D₁ = D₂) (hBC : cast (congrArg (MPSTensor d) hd) B = C)
    (hB : IsTransferIdempotent B) (hBne : Kraus.transferMap B ≠ 0)
    {b c : ℂ} (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) :
    IsIdempotentElem (Kraus.mixedMapLM
      (fun i ↦ b • cast (congrArg (MPSTensor d) h₁) B i)
      (fun i ↦ c • cast (congrArg (MPSTensor d) h₂) C i)) ↔ b = c := by
  cases hd
  simp only [cast_eq] at hBC
  subst C
  exact mixedMapLM_copy_idempotent_iff B hB hBne h₁ h₂ hb hc

private theorem cast_tensor_index {ι : Type*} {dim : ι → ℕ}
    (B : (j : ι) → MPSTensor d (dim j)) {j j' : ι} (h : j = j') :
    cast (congrArg (MPSTensor d) (congrArg dim h)) (B j) = B j' := by
  subst j'
  rfl

/-- The literal repeated-copy decomposition is transfer-idempotent precisely
when its weights have unit modulus, the effective phases in each class agree,
and its representative tensors are transfer-idempotent with vanishing mixed
transfer maps between distinct classes.

This is the transfer-map version of the corrected literal direct-sum
characterization, CPSV16, Theorem `charact-MPS`, lines 543–563. See
`docs/paper-gaps/cpsv16_rfp_isometry_scope.tex`. -/
theorem _root_.MPTensor.CanonicalFormData.BNTRefinement.isTransferIdempotent_iff_copy_phases
    {data : CanonicalFormData A} (ref : data.BNTRefinement) :
    IsTransferIdempotent A ↔
      (∀ k, ‖data.weights k‖ = 1) ∧
      (∀ k l, (data.classCopy k).1 = (data.classCopy l).1 →
        data.weights k * ref.copyPhase k = data.weights l * ref.copyPhase l) ∧
      (∀ j, IsTransferIdempotent (data.blocks (data.representativeIndex j))) ∧
      (∀ j j', j ≠ j' → Kraus.mixedMapLM (data.blocks (data.representativeIndex j))
        (data.blocks (data.representativeIndex j')) = 0) := by
  classical
  let R (j : Fin data.phaseClasses.g) := data.blocks (data.representativeIndex j)
  let μ (k : Fin data.r) := data.weights k * ref.copyPhase k
  let C (k : Fin data.r) (i : Fin d) := data.weights k • ref.regroupedBlocks k i
  let : ∀ k : Fin data.r, NeZero (data.dim k) := fun k ↦ ⟨(data.dim_pos k).ne'⟩
  have hphaseNorm (hw : ∀ k, ‖data.weights k‖ = 1) (k : Fin data.r) : ‖μ k‖ = 1 := by
    simp [μ, hw k, ref.copyPhaseNorm k]
  have hsame (hw : ∀ k, ‖data.weights k‖ = 1)
      (hRep : ∀ j, IsTransferIdempotent (R j)) {k l : Fin data.r}
      (heq : (data.classCopy k).1 = (data.classCopy l).1) :
      IsIdempotentElem (Kraus.mixedMapLM (C k) (C l)) ↔ μ k = μ l := by
    let j := (data.classCopy k).1
    let j' := (data.classCopy l).1
    have hd : data.dim (data.representativeIndex j) = data.dim (data.representativeIndex j') :=
      congrArg (fun s ↦ data.dim (data.representativeIndex s)) heq
    have hR : cast (congrArg (MPSTensor d) hd) (R j) = R j' :=
      cast_tensor_index R heq
    change IsIdempotentElem (Kraus.mixedMapLM
      (fun i ↦ data.weights k • ref.regroupedBlocks k i)
      (fun i ↦ data.weights l • ref.regroupedBlocks l i)) ↔ _
    rw [scaled_regrouped_eq data ref k, scaled_regrouped_eq data ref l]
    exact mixedMapLM_regrouped_pair_idempotent_iff (ref.copyDimEq k) (ref.copyDimEq l) hd hR
      (hRep j) (transferMap_ne_zero_of_isNormalTensor _ (ref.representativeNormal j))
      (hphaseNorm hw k) (hphaseNorm hw l)
  have heq : IsTransferIdempotent A ↔
      ∀ k l, IsIdempotentElem (Kraus.mixedMapLM (C k) (C l)) :=
    (regrouped_isTransferIdempotent_iff data ref).trans
      (isTransferIdempotent_directSumTensor_iff_pairwise_mixedMapLM_isIdempotentElem C)
  constructor
  · intro hA
    have hw (k : Fin data.r) : ‖data.weights k‖ = 1 :=
      (data.weight_norm_one_and_block_rfp hA k).1
    have hRep (j : Fin data.phaseClasses.g) : IsTransferIdempotent (R j) :=
      (data.weight_norm_one_and_block_rfp hA (data.representativeIndex j)).2
    exact ⟨hw, fun k l hkl ↦ (hsame hw hRep hkl).mp (heq.mp hA k l), hRep,
      ref.representative_mixedMapLM_eq_zero hA⟩
  · rintro ⟨hw, hph, hRep, hortho⟩
    apply heq.mpr
    intro k l
    by_cases hkl : (data.classCopy k).1 = (data.classCopy l).1
    · exact (hsame hw hRep hkl).mpr (hph k l hkl)
    · change IsIdempotentElem (Kraus.mixedMapLM
        (fun i ↦ data.weights k • ref.regroupedBlocks k i)
        (fun i ↦ data.weights l • ref.regroupedBlocks l i))
      rw [scaled_regrouped_eq data ref k, scaled_regrouped_eq data ref l]
      exact mixedMapLM_copy_idempotent_of_eq_zero _ _ (ref.copyDimEq k) (ref.copyDimEq l)
        _ _ (hortho _ _ hkl)


/-- **The isometry characterization for all virtual copies.** A canonical
tensor is transfer-idempotent exactly when the effective phases agree
within each class and the representatives have simultaneous square-root
isometry forms. The original weights all have unit modulus. The joint
physical isometry is indexed by the representatives rather than by their
literal virtual copies.

This is the literal virtual direct-sum version of CPSV16, Theorem
`charact-MPS`, lines 543–563. See
`docs/paper-gaps/cpsv16_rfp_isometry_scope.tex` for the printed
independent-phase and simultaneous physical direct-sum conditions. -/
theorem _root_.MPTensor.CanonicalFormData.BNTRefinement.isTransferIdempotent_iff_copy_isometry
    {data : CanonicalFormData A} (ref : data.BNTRefinement) :
    IsTransferIdempotent A ↔
      (∀ k, ‖data.weights k‖ = 1) ∧
      (∀ k l, (data.classCopy k).1 = (data.classCopy l).1 →
        data.weights k * ref.copyPhase k = data.weights l * ref.copyPhase l) ∧
      ∃ (X : (j : Fin data.phaseClasses.g) →
          Matrix (Fin (data.dim (data.representativeIndex j)))
            (Fin (data.dim (data.representativeIndex j))) ℂ)
        (Λ : (j : Fin data.phaseClasses.g) →
          Fin (data.dim (data.representativeIndex j)) → ℝ)
        (U : (j : Fin data.phaseClasses.g) → MPSTensor d (data.dim (data.representativeIndex j))),
        (∀ j, (X j).det ≠ 0) ∧
        (∀ j k, 0 < Λ j k) ∧
        (∀ j, ∑ k, Λ j k = 1) ∧
        (∀ j i, data.blocks (data.representativeIndex j) i = X j *
          Matrix.diagonal (fun k ↦ (Real.sqrt (Λ j k) : ℂ)) * U j i * (X j)⁻¹) ∧
        IsResidualIsometryFamily U := by
  constructor
  · intro h
    obtain ⟨hw, hphase, -, -⟩ := ref.isTransferIdempotent_iff_copy_phases.mp h
    exact ⟨hw, hphase, ref.exists_residualIsometryFamily_of_isTransferIdempotent h⟩
  · rintro ⟨hw, hphase, X, Λ, U, hX, hpos, htr, hrec, hU⟩
    refine ref.isTransferIdempotent_iff_copy_phases.mpr ⟨hw, hphase, ?_, ?_⟩
    · intro j
      refine isTransferIdempotent_of_isIsometryCanonicalForm _
        ⟨X j, Λ j, U j, hX j, hpos j, htr j, ?_, hrec j⟩
      rintro ⟨a, b⟩ ⟨a', b'⟩
      simpa only [mul_comm, Prod.mk.injEq, eq_comm] using hU.1 j a' b' a b
    · intro j k hjk
      have hzero := mixedMapLM_eq_zero_of_residual_entries (U j) (U k) (hU.2 j k hjk)
      apply LinearMap.ext
      intro Y
      rw [mixedMapLM_conj_apply _ (U j) _ (U k) (X j) _ (X k) _ (hrec j) (hrec k), hzero]
      simp

end BNTRefinement

end CanonicalFormData

/-- The residual columns of two nonzero scalar multiples of the same tensor
cannot form orthogonal summands of the family isometry. The diagonal and mixed Gram sums
differ only by nonzero scalar factors. This describes the obstruction to
placing literal copies in separate physical sectors in arXiv:1606.00608,
lines 551–563. See `docs/paper-gaps/cpsv16_rfp_isometry_scope.tex`. -/
theorem not_isResidualIsometryFamily_of_two_phase_copies {d D : ℕ} [NeZero D]
    (B : MPSTensor d D) (c : Fin 2 → ℂ) (hc₀ : c 0 ≠ 0) (hc₁ : c 1 ≠ 0) :
    ¬ IsResidualIsometryFamily (fun (j : Fin 2) i ↦ c j • B i) := by
  intro h
  have hdiag := h.1 0 0 0 0 0
  have hcross := h.2 0 1 (by decide) 0 0 0 0
  simp only [Matrix.smul_apply, smul_eq_mul, and_self, ite_true] at hdiag hcross
  have hgram (j k : Fin 2) :
      ∑ i, (c j * B i 0 0) * star (c k * B i 0 0) =
        (c j * star (c k)) * ∑ i, B i 0 0 * star (B i 0 0) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [star_mul]
      ring
  rw [hgram] at hdiag hcross
  have hzero := (mul_eq_zero.mp hcross).resolve_left (mul_ne_zero hc₀ (star_ne_zero.mpr hc₁))
  rw [hzero, mul_zero] at hdiag
  exact zero_ne_one hdiag

/-- Two scalar copies with weights `1` and `-1` obey the unit-modulus
condition in arXiv:1606.00608, Theorem 3.11, but their literal virtual direct
sum has nonidempotent transfer. The sole representative has the square-root
isometry form and a joint residual isometry on its one class.
See `docs/paper-gaps/cpsv16_rfp_isometry_scope.tex`. -/
theorem canonicalForm_opposite_scalar_copies_not_isTransferIdempotent :
    let B : MPSTensor 1 1 := fun _ ↦ 1
    let A := toTensorFromBlocks (dim := fun _ : Fin 2 ↦ 1)
      (![1, -1] : Fin 2 → ℂ) (fun _ ↦ B)
    IsCanonicalForm A ∧ IsResidualIsometryFamily (fun _ : Fin 1 ↦ B) ∧
      ¬ IsTransferIdempotent A := by
  intro B A
  have hB : Kraus.transferMap B = LinearMap.id := by
    ext X i j
    simp [B]
  have hidemB : IsTransferIdempotent B := by
    rw [IsTransferIdempotent, hB]
    exact IsIdempotentElem.one
  have hBne : Kraus.transferMap B ≠ 0 := by
    rw [hB]
    intro h
    have hz := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℂ ↦ M 0 0)
      (LinearMap.congr_fun h (1 : Matrix (Fin 1) (Fin 1) ℂ))
    simp at hz
  have hnorm := isNormalTensor_of_bondDim_one_of_transferMap_eq_id B hB
  refine ⟨(CanonicalFormData.ofBlocks (fun _ : Fin 2 ↦ Nat.one_pos)
    (![1, -1] : Fin 2 → ℂ) (by intro i; fin_cases i <;> simp)
    (fun _ ↦ B) (fun _ ↦ hnorm)).isCanonicalForm, ?_, ?_⟩
  · constructor
    · intro j a b a' b'
      fin_cases a
      fin_cases b
      fin_cases a'
      fin_cases b'
      simp [B]
    · intro j k hjk
      exact (hjk (Subsingleton.elim _ _)).elim
  · intro hA
    have hdir (i : Fin 1) : A i =
        directSumTensor (dim := fun _ : Fin 2 ↦ 1)
          (fun k i ↦ (![1, -1] : Fin 2 → ℂ) k • B i) i := rfl
    rw [funext hdir] at hA
    have hpair := (isTransferIdempotent_directSumTensor_iff_pairwise_mixedMapLM_isIdempotentElem
      _).mp hA 0 1
    have hminus : IsIdempotentElem ((-1 : ℂ) • Kraus.transferMap B) := by
      simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val', Matrix.head_cons,
        Matrix.empty_val', Kraus.mixedMapLM_smul, Kraus.mixedMapLM_self, map_neg, map_one,
        one_mul] using hpair
    have : (-1 : ℂ) = 1 :=
      (isIdempotentElem_smul_transferMap_iff B hidemB hBne (by norm_num)).mp hminus
    norm_num at this

section IsCanonicalForm

open MPTensor.IsCanonicalForm

set_option linter.style.longLine false in
/-- Predicate-level form of Corollary 3.12: for the canonical witness data and its chosen BNT
refinement, the representative blocks possess simultaneous square-root isometry forms with a
joint residual-isometry family.

Source: arXiv:1606.00608, Corollary `III.cor3`, lines 583--590. -/
theorem
    _root_.MPTensor.IsCanonicalForm.exists_bntRefinement_residualIsometryFamily_of_isTransferIdempotent
    (hCF : IsCanonicalForm A) (hRFP : IsTransferIdempotent A) :
    ∃ (X : (j : Fin hCF.data.phaseClasses.g) →
        Matrix (Fin (hCF.data.dim (hCF.data.representativeIndex j)))
          (Fin (hCF.data.dim (hCF.data.representativeIndex j))) ℂ)
      (Λ : (j : Fin hCF.data.phaseClasses.g) →
        Fin (hCF.data.dim (hCF.data.representativeIndex j)) → ℝ)
      (U : (j : Fin hCF.data.phaseClasses.g) →
        MPSTensor d (hCF.data.dim (hCF.data.representativeIndex j))),
      (∀ j, (X j).det ≠ 0) ∧
      (∀ j k, 0 < Λ j k) ∧
      (∀ j, ∑ k, Λ j k = 1) ∧
      (∀ j i, hCF.data.blocks (hCF.data.representativeIndex j) i =
        X j * Matrix.diagonal (fun k => (Real.sqrt (Λ j k) : ℂ)) *
          U j i * (X j)⁻¹) ∧
      IsResidualIsometryFamily U := by
  let ref := CanonicalFormData.bntRefinement hCF.data
  exact ref.exists_residualIsometryFamily_of_isTransferIdempotent hRFP

end IsCanonicalForm

end MPSTensor

end
