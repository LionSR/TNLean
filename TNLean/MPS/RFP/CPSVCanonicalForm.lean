/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.CanonicalForm.RenormalizationFixedPoint.ResidualIsometry
import TNLean.MPS.CanonicalForm.NormalBlocks.NormalTensorGauge
import TNLean.MPS.CanonicalForm.NormalBlocks.NormalTensorTPGauge
import TNLean.MPS.Tensor.DirectSum.BlockGauge
import TNLean.MPS.Tensor.DirectSum.IrreducibleDecomposition
import TNLean.MPS.Transfer.Scaling
import QICLean.Analysis.Order.ComplexPhasePositivity
import QICLean.Kraus.Transfer
import QICLean.Spectral.Radius.SpectralRadius
import TNLean.MPS.CanonicalForm.RenormalizationFixedPoint.StructuralFull
import TNLean.MPS.CanonicalForm.BNTPresentation.Refinement
import TNLean.MPS.CanonicalForm.RenormalizationFixedPoint.BNTOrthogonality
import TNLean.MPS.CanonicalForm.NormalBlocks.NormalTensorDichotomy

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

This file proves the first part of arXiv:1606.00608, Corollary 3.12
(lines 583--590), using the observation in its proof at line 1303 that every
normal-tensor block of a renormalization fixed point is itself a
renormalization fixed point.
-/

@[expose] public section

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
      Kraus.mapLM A X = Uᴴ * Kraus.mapLM B (U * X * Uᴴ) * U := by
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
    change Kraus.mapLM B * Kraus.mapLM B = Kraus.mapLM B
    apply LinearMap.ext
    intro Y
    have hAY := LinearMap.congr_fun hA (Uᴴ * Y * U)
    simp only [mul_apply_eq_comp, hTransfer, hCancel] at hAY
    have h := congrArg (fun Z => U * Z * Uᴴ) hAY
    simpa only [mul_apply_eq_comp, hCancel] using h
  · intro hB
    change Kraus.mapLM A * Kraus.mapLM A = Kraus.mapLM A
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
  let E := Kraus.mapLM A
  let Eclm := (Module.End.toContinuousLinearMap (Matrix (Fin R) (Fin R) ℂ)) E
  let q := c * starRingEnd ℂ c
  have hq : q ≠ 0 := mul_ne_zero hc ((map_ne_zero (starRingEnd ℂ)).2 hc)
  have hMap : Kraus.mapLM (fun i => c • A i) = q • E := by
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
    have hEnd : IsIdempotentElem (Kraus.mapLM (fun i => c • A i)) := hRFP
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
  have hqNorm : ‖q‖ = 1 := congrArg NNReal.toReal hqNormNN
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

private theorem transferMap_ne_zero_of_isNormalTensor {d D : ℕ}
    (A : MPSTensor d D) (hA : IsNormalTensor A) : Kraus.mapLM A ≠ 0 := by
  let : NeZero D := ⟨hA.bondDim_ne_zero⟩
  intro hzero
  have hr := hA.spectral_radius_one
  change spectralRadius ℂ
    (Module.End.toContinuousLinearMap (Matrix (Fin D) (Fin D) ℂ) (Kraus.mapLM A)) = 1 at hr
  rw [hzero, map_zero, spectralRadius_zero] at hr
  exact zero_ne_one hr

/-- Blocks with jointly isometric residual tensors have zero mixed transfer maps. -/
private theorem mixedMapLM_eq_zero_of_residualIsometryFamily {r : ℕ} {dim : Fin r → ℕ}
    {B U : (k : Fin r) → MPSTensor d (dim k)} (hU : IsResidualIsometryFamily U)
    {X : (k : Fin r) → Matrix (Fin (dim k)) (Fin (dim k)) ℂ} {Λ : (k : Fin r) → Fin (dim k) → ℝ}
    (hrec : ∀ k i, B k i =
      X k * Matrix.diagonal (fun a ↦ (Real.sqrt (Λ k a) : ℂ)) * U k i * (X k)⁻¹)
    {k l : Fin r} (hkl : k ≠ l) : Kraus.mixedMapLM (B k) (B l) = 0 := by
  refine LinearMap.ext fun Y ↦ ?_
  rw [mixedMapLM_conj_apply _ (U k) _ (U l) (X k) _ (X l) _ (hrec k) (hrec l),
    mixedMapLM_eq_zero_of_residual_entries (U k) (U l) (hU.2 k l hkl)]
  simp

/-- A block with a normalized square-root form over an isometric residual family is
transfer-idempotent. -/
private theorem isTransferIdempotent_of_residualIsometryFamily {r : ℕ} {dim : Fin r → ℕ}
    {B U : (k : Fin r) → MPSTensor d (dim k)} (hU : IsResidualIsometryFamily U)
    {X : (k : Fin r) → Matrix (Fin (dim k)) (Fin (dim k)) ℂ} {Λ : (k : Fin r) → Fin (dim k) → ℝ}
    (hX : ∀ k, (X k).det ≠ 0) (hpos : ∀ k a, 0 < Λ k a) (htr : ∀ k, ∑ a, Λ k a = 1)
    (hrec : ∀ k i, B k i =
      X k * Matrix.diagonal (fun a ↦ (Real.sqrt (Λ k a) : ℂ)) * U k i * (X k)⁻¹)
    (k : Fin r) : IsTransferIdempotent (B k) := by
  refine isTransferIdempotent_of_isIsometryCanonicalForm _
    ⟨X k, Λ k, U k, hX k, hpos k, htr k, ?_, hrec k⟩
  rintro ⟨a, b⟩ ⟨a', b'⟩
  simpa only [mul_comm, Prod.mk.injEq, eq_comm] using hU.1 k a' b' a b

private theorem mixedMapLM_eq_zero_of_gaugePhaseEquiv_cast {D₁ D₂ : ℕ}
    {B : MPSTensor d D₁} {C : MPSTensor d D₂} (h : D₁ = D₂)
    (hBC : GaugePhaseEquiv (cast (congrArg (MPSTensor d) h) B) C)
    (hzero : Kraus.mixedMapLM B C = 0) : Kraus.mapLM C = 0 := by
  subst h
  rw [← Kraus.mixedMapLM_self]
  exact mixedMapLM_eq_zero_of_gaugePhaseEquiv hBC.symm (GaugeEquiv.refl C).toGaugePhaseEquiv hzero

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

/-- A tensor in canonical form is transfer-idempotent exactly when the mixed transfer maps of all
pairs of weighted blocks are idempotent (arXiv:1606.00608, lines 214--246 and 546--554). -/
theorem _root_.MPTensor.CanonicalFormData.isTransferIdempotent_iff_pairwise
    (data : CanonicalFormData A) :
    IsTransferIdempotent A ↔ ∀ k l, IsIdempotentElem
      ((data.weights k * starRingEnd ℂ (data.weights l)) •
        Kraus.mixedMapLM (data.blocks k) (data.blocks l)) := by
  have : ∀ k, NeZero (data.dim k) := fun k ↦ ⟨(data.dim_pos k).ne'⟩
  simp only [← Kraus.mixedMapLM_smul]
  exact (isTransferIdempotent_coisometry_reconstruction_iff A
    (toTensorFromBlocks data.weights data.blocks)
    data.ambient_coisometry data.coisometric data.reconstruct).trans
    (isTransferIdempotent_directSumTensor_iff_pairwise_mixedMapLM_isIdempotentElem
      fun k i ↦ data.weights k • data.blocks k i)

/-- Two blocks of a canonical-form fixed point which are not equal up to a gauge and a scalar have
zero mixed transfer map. This is the cross-block equation of arXiv:1606.00608, Theorem
`charact-MPS`, lines 546--554, in transfer-map form. -/
theorem _root_.MPTensor.CanonicalFormData.mixedMapLM_eq_zero_of_not_gaugePhaseEquiv
    (data : CanonicalFormData A) (hRFP : IsTransferIdempotent A) {k l : Fin data.r}
    (hNot : ∀ hdim : data.dim k = data.dim l,
      ¬ GaugePhaseEquiv (cast (congrArg (MPSTensor d) hdim) (data.blocks k)) (data.blocks l)) :
    Kraus.mixedMapLM (data.blocks k) (data.blocks l) = 0 :=
  (data.blocks_normal k).mixedMapLM_eq_zero_of_isIdempotentElem_smul (data.blocks_normal l) hNot
    (by rw [norm_mul, RCLike.norm_conj, (data.weight_norm_one_and_block_rfp hRFP k).1,
      (data.weight_norm_one_and_block_rfp hRFP l).1, one_mul])
    (data.isTransferIdempotent_iff_pairwise.mp hRFP k l)

/-- **The isometry characterization with physical sectors for all blocks.** The blocks of a
canonical form have unit weights and simultaneous square-root forms whose residual tensors are
jointly isometric over *all* blocks exactly when the tensor is transfer-idempotent and no two
blocks are equal up to a gauge and a scalar.

This is the reading of arXiv:1606.00608, Theorem `charact-MPS`, lines 543--563, in which every
block `(j, q)` occupies its own physical and virtual summand. Such blocks are never copies of each
other, so the printed form then describes the fixed points without repeated copies. See
`docs/paper-gaps/cpsv16_rfp_isometry_scope.tex`. -/
theorem _root_.MPTensor.CanonicalFormData.isTransferIdempotent_and_inequivalent_iff_block_isometry
    (data : CanonicalFormData A) :
    (IsTransferIdempotent A ∧ BlocksNotGaugePhaseEquiv (α := Fin d) data.blocks) ↔
      (∀ k, ‖data.weights k‖ = 1) ∧
      ∃ (X : (k : Fin data.r) → Matrix (Fin (data.dim k)) (Fin (data.dim k)) ℂ)
        (Λ : (k : Fin data.r) → Fin (data.dim k) → ℝ)
        (U : (k : Fin data.r) → MPSTensor d (data.dim k)),
        (∀ k, (X k).det ≠ 0) ∧ (∀ k a, 0 < Λ k a) ∧ (∀ k, ∑ a, Λ k a = 1) ∧
        (∀ k i, data.blocks k i =
          X k * Matrix.diagonal (fun a ↦ (Real.sqrt (Λ k a) : ℂ)) * U k i * (X k)⁻¹) ∧
        IsResidualIsometryFamily U := by
  constructor
  · rintro ⟨hRFP, hNot⟩
    exact ⟨fun k ↦ (data.weight_norm_one_and_block_rfp hRFP k).1,
      exists_residualIsometryFamily_of_isIsometryCanonicalForm _
        (fun k ↦ (data.blocks_normal k).isTransferIdempotent_iff_isIsometryCanonicalForm.mp
          (data.weight_norm_one_and_block_rfp hRFP k).2)
        fun k l hkl ↦ data.mixedMapLM_eq_zero_of_not_gaugePhaseEquiv hRFP (hNot k l hkl)⟩
  · rintro ⟨hw, X, Λ, U, hX, hpos, htr, hrec, hU⟩
    have hzero (k l : Fin data.r) (hkl : k ≠ l) :
        Kraus.mixedMapLM (data.blocks k) (data.blocks l) = 0 :=
      mixedMapLM_eq_zero_of_residualIsometryFamily hU hrec hkl
    refine ⟨data.isTransferIdempotent_iff_pairwise.mpr fun k l ↦ ?_, fun k l hkl hdim hEq ↦ ?_⟩
    · obtain rfl | hkl := eq_or_ne k l
      · rw [Kraus.mixedMapLM_self, Complex.mul_conj, Complex.normSq_eq_norm_sq, hw k, one_pow,
          Complex.ofReal_one, one_smul]
        exact isTransferIdempotent_of_residualIsometryFamily hU hX hpos htr hrec k
      · rw [hzero k l hkl, smul_zero]
        exact IsIdempotentElem.zero
    · have : NeZero (data.dim l) := ⟨(data.dim_pos l).ne'⟩
      have hself := mixedMapLM_eq_zero_of_gaugePhaseEquiv_cast hdim hEq (hzero k l hkl)
      exact transferMap_ne_zero_of_isNormalTensor _ (data.blocks_normal l) hself

section BNTRefinement

open MPTensor.CanonicalFormData.BNTRefinement

/-- Distinct phase-class representatives of a canonical-form fixed point
have zero mixed transfer maps. This is the cross-block equation of
arXiv:1606.00608, Theorem `charact-MPS`, lines 546--554, in transfer-map form. -/
theorem _root_.MPTensor.CanonicalFormData.representative_mixedMapLM_eq_zero
    (data : CanonicalFormData A)
    (hRFP : IsTransferIdempotent A) (j k : Fin data.phaseClasses.g) (hjk : j ≠ k) :
    Kraus.mixedMapLM (data.blocks (data.representativeIndex j))
      (data.blocks (data.representativeIndex k)) = 0 :=
  data.mixedMapLM_eq_zero_of_not_gaugePhaseEquiv hRFP (data.phaseClasses.blocks_not_equiv j k hjk)

/-- The chosen phase-class representatives of a literal CPSV canonical-form
renormalization fixed point have simultaneous square-root isometry canonical forms, and their
residual tensors satisfy the full joint residual-isometry equation.

Distinct representatives are not gauge-phase equivalent; the idempotence of every
mixed pair is inherited from the retained direct sum. After independent trace-preserving Perron
gauges, the mixed spectral gap forces each off-diagonal map to vanish. The conclusion includes
the empty family.

The square-root diagonal follows TNLean's corrected convention for arXiv:1606.00608,
Corollary `III.cor3`, lines 583--590; see `IsIsometryCanonicalForm`. -/
theorem _root_.MPTensor.CanonicalFormData.exists_residualIsometryFamily_of_isTransferIdempotent
    (data : CanonicalFormData A)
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
    (fun j ↦ (data.blocks_normal (data.representativeIndex
        j)).isTransferIdempotent_iff_isIsometryCanonicalForm.mp
      (data.weight_norm_one_and_block_rfp hRFP (data.representativeIndex j)).2)
    (data.representative_mixedMapLM_eq_zero hRFP)

private theorem mixedMapLM_copy_idempotent_iff {d D₁ D₂ D : ℕ}
    (A : MPSTensor d D) (hA : IsTransferIdempotent A) (hA_ne : Kraus.mapLM A ≠ 0)
    (h₁ : D = D₁) (h₂ : D = D₂) {c e : ℂ} (hc : ‖c‖ = 1) (he : ‖e‖ = 1) :
    IsIdempotentElem (Kraus.mixedMapLM
      (fun i ↦ c • cast (congrArg (MPSTensor d) h₁) A i)
      (fun i ↦ e • cast (congrArg (MPSTensor d) h₂) A i)) ↔ c = e := by
  subst D₁
  subst D₂
  simp only [cast_eq, Kraus.mixedMapLM_smul, Kraus.mixedMapLM_self]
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

private theorem isTransferIdempotent_iff_representative_copies (data : CanonicalFormData A)
    (ref : data.BNTRefinement) :
    IsTransferIdempotent A ↔
      IsTransferIdempotent (directSumTensor fun k i ↦ (data.weights k * ref.copyPhase k) •
        cast (congrArg (MPSTensor d) (ref.copyDimEq k))
          (data.blocks (data.representativeIndex (data.classCopy k).1)) i) := by
  let R (k : Fin data.r) := cast (congrArg (MPSTensor d) (ref.copyDimEq k))
    (data.blocks (data.representativeIndex (data.classCopy k).1))
  have hGauge : GaugeEquiv (toTensorFromBlocks data.weights fun k i ↦ ref.copyPhase k • R k i)
      (toTensorFromBlocks data.weights data.blocks) :=
    gaugeEquiv_toTensorFromBlocks_of_blockGauge _ _ _ fun k ↦ ⟨ref.copyGauge k, fun i ↦ by
      rw [ref.blocks_eq k i, Matrix.mul_smul, Matrix.smul_mul]⟩
  have hEq : (toTensorFromBlocks data.weights fun k i ↦ ref.copyPhase k • R k i) =
      directSumTensor fun k i ↦ (data.weights k * ref.copyPhase k) • R k i := by
    simp only [mul_smul]
    rfl
  rw [← hEq, hGauge.isTransferIdempotent_iff]
  exact isTransferIdempotent_coisometry_reconstruction_iff A
    (toTensorFromBlocks data.weights data.blocks) data.ambient_coisometry
    data.coisometric data.reconstruct

-- The equality of phase classes can be transported without rewriting any dependent copy gauges.
private theorem mixedMapLM_copy_pair_idempotent_iff {E₁ E₂ D₁ D₂ : ℕ}
    {B : MPSTensor d D₁} {C : MPSTensor d D₂} (h₁ : D₁ = E₁) (h₂ : D₂ = E₂)
    (hd : D₁ = D₂) (hBC : cast (congrArg (MPSTensor d) hd) B = C)
    (hB : IsTransferIdempotent B) (hBne : Kraus.mapLM B ≠ 0)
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
  let C (k : Fin data.r) (i : Fin d) := μ k • cast (congrArg (MPSTensor d) (ref.copyDimEq k))
    (R (data.classCopy k).1) i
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
    exact mixedMapLM_copy_pair_idempotent_iff (ref.copyDimEq k) (ref.copyDimEq l) hd hR
      (hRep j) (transferMap_ne_zero_of_isNormalTensor _
        (data.blocks_normal (data.representativeIndex j)))
      (hphaseNorm hw k) (hphaseNorm hw l)
  have heq : IsTransferIdempotent A ↔
      ∀ k l, IsIdempotentElem (Kraus.mixedMapLM (C k) (C l)) :=
    (isTransferIdempotent_iff_representative_copies data ref).trans
      (isTransferIdempotent_directSumTensor_iff_pairwise_mixedMapLM_isIdempotentElem C)
  constructor
  · intro hA
    have hw (k : Fin data.r) : ‖data.weights k‖ = 1 :=
      (data.weight_norm_one_and_block_rfp hA k).1
    have hRep (j : Fin data.phaseClasses.g) : IsTransferIdempotent (R j) :=
      (data.weight_norm_one_and_block_rfp hA (data.representativeIndex j)).2
    exact ⟨hw, fun k l hkl ↦ (hsame hw hRep hkl).mp (heq.mp hA k l), hRep,
      data.representative_mixedMapLM_eq_zero hA⟩
  · rintro ⟨hw, hph, hRep, hortho⟩
    apply heq.mpr
    intro k l
    by_cases hkl : (data.classCopy k).1 = (data.classCopy l).1
    · exact (hsame hw hRep hkl).mpr (hph k l hkl)
    · exact mixedMapLM_copy_idempotent_of_eq_zero _ _ (ref.copyDimEq k) (ref.copyDimEq l)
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
    exact ⟨hw, hphase, data.exists_residualIsometryFamily_of_isTransferIdempotent h⟩
  · rintro ⟨hw, hphase, X, Λ, U, hX, hpos, htr, hrec, hU⟩
    refine ref.isTransferIdempotent_iff_copy_phases.mpr ⟨hw, hphase, ?_, ?_⟩
    · exact isTransferIdempotent_of_residualIsometryFamily hU hX hpos htr hrec
    · exact fun j k hjk ↦ mixedMapLM_eq_zero_of_residualIsometryFamily hU hrec hjk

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
  have hB : Kraus.mapLM B = LinearMap.id := by
    ext X i j
    simp [B]
  have hidemB : IsTransferIdempotent B := by
    rw [IsTransferIdempotent, hB]
    exact IsIdempotentElem.one
  have hBne : Kraus.mapLM B ≠ 0 := by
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
    have hminus : IsIdempotentElem ((-1 : ℂ) • Kraus.mapLM B) := by
      simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val', Matrix.head_cons,
        Matrix.empty_val', Kraus.mixedMapLM_smul, Kraus.mixedMapLM_self, map_neg, map_one,
        one_mul] using hpair
    have : (-1 : ℂ) = 1 :=
      (isIdempotentElem_smul_transferMap_iff B hidemB hBne (by norm_num)).mp hminus
    norm_num at this

end MPSTensor

end
