/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.Joint.JointMixedParentCommutation
import Mathlib.RingTheory.PiTensorProduct
import QICLean.ManyBody.Hamiltonian.LocalTermTranslates
import TNLean.MPS.ParentHamiltonian.BlockGroundSpace.BlockSumIntervalSpaces
import TNLean.MPS.ParentHamiltonian.Gap.BlockParentGap
import TNLean.MPS.ParentHamiltonian.Gap.Comparison.FiniteRangeKnabeGap
import TNLean.MPS.ParentHamiltonian.ParentInteraction.Transport
import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.Gap.MixedEndpointOpenKernel
import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.Joint.JointInsertedOpenKernel
import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.Joint.JointMixedEndpointOpenGap
import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.Joint.JointMixedEndpointPeriodicGap
import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.Joint.JointMixedEndpointRightPeriodicGap
import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.Joint.JointMixedEndpointSupport
import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.Joint.JointMixedPathGap
import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.Joint.JointMixedPathGroundSpace
import TNLean.MPS.Symmetry.MPOSymmetry.OperatorInstances
import TNLean.MPS.Tensor.Gauge.JointOneSiteSpan
import TNLean.Tactic.MatrixReciprocalSmul
import QICLean.Analysis.Topology.MatrixRankClosed
import QICLean.Spectral.Gap.EigenvalueGap

/-!
# Physically weighted joint mixed path, endpoint parent equality, and uniform `[0, 1]` gap

For simultaneously one-site spanning endpoint block families `A₀, A₁` with `D₀ x, D₁ x > 0` and
positive block weights `w : Fin s → ℝ` (`∀ x, 0 < w x`), this module defines the physically
rescaled joint mixed path `weightedJointMixedEndpointInterpolation w A₀ A₁ γ x p = s_w(p) •
jointMixedEndpointInterpolation A₀ A₁ γ x p` (`s_w(p) = (jointPhysWeight w p)⁻¹/²`) and its
continuous extended two-site parent interaction `weightedJointMixedEndpointParentInteraction`.

1. **`S_w^{\otimes L}` factorization:** `blockInsertedBoundaryMap` and `blockPeriodicMpvMapES`
   factor through the invertible diagonal scaling `jointWeightScaleCLM w L`, yielding simultaneous
   one-site spanning, constant boundary rank, continuity on `ℝ`, canonical parent agreement on
   `(0, 1)`, linear independence of periodic block states on `[0, 1]`, and verbatim equality of
   periodic MPS vectors with the unweighted endpoints at `γ = 0, 1`.
2. **Verbatim endpoint parent equality:** via `R_x^(0) = diag(I_{D₀ x}, w_x⁻¹/² I_{D₁ x})` at
   `γ = 0` and `R_x^(1) = diag(w_x⁻¹/² I_{D₀ x}, I_{D₁ x})` at `γ = 1`, the extended boundary
   ranges for every `L ≥ 2` coincide literally with the unweighted endpoint ranges (`h_w(0) = h(0)`
   and `h_w(1) = h(1)`), transferring endpoint periodic ground spaces and uniform open/periodic
   endpoint gaps verbatim. Compactness of `[0, 1]` + interior Knabe gives a uniform gap `δ > 0`.

Source: Garre-Rubio–Lootens–Molnár, arXiv:2203.12563v3, Section 5, lines 1690–1777; finite-window
compactness follows arXiv:1010.3732, Appendix A, lines 2575–2578.
-/

@[expose] public section

open MPTensor ManyBody ManyBody.Interaction

open scoped BigOperators Topology ComplexOrder

namespace MPSTensor.MPOSymmetry

-- `simp` would otherwise search for a nonemptiness instance of every index type it meets.
attribute [-simp] Finset.univ_eq_empty Fintype.card_eq_zero

noncomputable section

variable {d₀ d₁ s : ℕ} {D₀ D₁ : Fin s → ℕ}

section Definitions

/-- Positive inverse square-root physical weight `s_w(p) = (jointPhysWeight w p)⁻¹/²`:
`1` on `00`/`11` and `w x⁻¹/²` on `01_x`/`10_x`. Source: GLM23, arXiv:2203.12563v3, Section 5. -/
def jointPhysInvSqrtWeight (w : Fin s → ℝ)
    (p : Fin (jointMixedPhysicalDim d₀ d₁ D₀ D₁)) : ℂ :=
  (((Real.sqrt (jointPhysWeight w ((Fintype.equivFin _).symm p)))⁻¹ : ℝ) : ℂ)

/-- Nonvanishing of `jointPhysInvSqrtWeight w p` for positive block weights `w`. -/
theorem jointPhysInvSqrtWeight_ne_zero {w : Fin s → ℝ} (hw : ∀ x, 0 < w x)
    (p : Fin (jointMixedPhysicalDim d₀ d₁ D₀ D₁)) :
    jointPhysInvSqrtWeight (d₀ := d₀) (d₁ := d₁) (D₀ := D₀) (D₁ := D₁) w p ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_pos.mpr (jointPhysWeight_pos hw _)).ne')

/-- For constant unit block weights `w ≡ 1`, `jointPhysInvSqrtWeight` is identically `1`. -/
@[simp] theorem jointPhysInvSqrtWeight_one (p : Fin (jointMixedPhysicalDim d₀ d₁ D₀ D₁)) :
    jointPhysInvSqrtWeight (d₀ := d₀) (d₁ := d₁) (D₀ := D₀) (D₁ := D₁) (fun _ ↦ 1) p = 1 := by
  simp [jointPhysInvSqrtWeight]

variable (w : Fin s → ℝ)
variable (A₀ : (x : Fin s) → MPSTensor d₀ (D₀ x)) (A₁ : (x : Fin s) → MPSTensor d₁ (D₁ x))

/-- Physically weighted joint mixed base tensor `B_{w,x}^p = s_w(p) • B_x^p`.
Source: GLM23, arXiv:2203.12563v3, Section 5, lines 1695–1704. -/
def weightedJointMixedEndpointBase (x : Fin s) :
    MPSTensor (jointMixedPhysicalDim d₀ d₁ D₀ D₁) (D₀ x + D₁ x) :=
  fun p ↦ jointPhysInvSqrtWeight w p • jointMixedEndpointBase A₀ A₁ x p

/-- Physically weighted joint mixed interpolating tensor `A_{w,x}^p(γ) = s_w(p) • A_x^p(γ)`.
Source: GLM23, arXiv:2203.12563v3, Section 5, lines 1695–1704. -/
def weightedJointMixedEndpointInterpolation (γ : ℝ) (x : Fin s) :
    MPSTensor (jointMixedPhysicalDim d₀ d₁ D₀ D₁) (D₀ x + D₁ x) :=
  fun p ↦ jointPhysInvSqrtWeight w p • jointMixedEndpointInterpolation A₀ A₁ γ x p

/-- Right multiplication of `weightedJointMixedEndpointBase` by `bondInterpolationMatrix`
recovers `weightedJointMixedEndpointInterpolation`. -/
theorem weightedJointMixedEndpointInterpolation_eq_base_mul (γ : ℝ) (x : Fin s)
    (p : Fin (jointMixedPhysicalDim d₀ d₁ D₀ D₁)) :
    weightedJointMixedEndpointInterpolation w A₀ A₁ γ x p =
      weightedJointMixedEndpointBase w A₀ A₁ x p * bondInterpolationMatrix (D₀ x) (D₁ x) γ := by
  simp only [weightedJointMixedEndpointInterpolation, weightedJointMixedEndpointBase,
    jointMixedEndpointInterpolation, Matrix.smul_mul]

/-- Continuous extended two-site parent interaction for the physically weighted joint mixed path.
Source: GLM23, arXiv:2203.12563v3, Section 5, lines 1690–1777. -/
def weightedJointMixedEndpointParentInteraction (γ : ℝ) :
    Matrix (Cfg (jointMixedPhysicalDim d₀ d₁ D₀ D₁) 2)
      (Cfg (jointMixedPhysicalDim d₀ d₁ D₀ D₁) 2) ℂ :=
  Matrix.toEuclideanLin.symm (1 - (blockInsertedBoundaryMap
    (weightedJointMixedEndpointBase w A₀ A₁)
    (fun x ↦ bondInterpolationMatrix (D₀ x) (D₁ x) γ) 2).range.starProjection).toLinearMap

/-- For constant unit weights `w ≡ 1`, `weightedJointMixedEndpointBase` equals
`jointMixedEndpointBase`. -/
@[simp] theorem weightedJointMixedEndpointBase_const_one :
    weightedJointMixedEndpointBase (fun _ ↦ 1) A₀ A₁ = jointMixedEndpointBase A₀ A₁ := by
  funext x p; simp [weightedJointMixedEndpointBase]

/-- For constant unit weights `w ≡ 1`, `weightedJointMixedEndpointInterpolation` equals
`jointMixedEndpointInterpolation`. -/
@[simp] theorem weightedJointMixedEndpointInterpolation_const_one (γ : ℝ) :
    weightedJointMixedEndpointInterpolation (fun _ ↦ 1) A₀ A₁ γ =
      jointMixedEndpointInterpolation A₀ A₁ γ := by
  funext x p; simp [weightedJointMixedEndpointInterpolation]

/-- For constant unit weights `w ≡ 1`, `weightedJointMixedEndpointParentInteraction` equals
`jointMixedEndpointParentInteraction`. -/
@[simp] theorem weightedJointMixedEndpointParentInteraction_const_one (γ : ℝ) :
    weightedJointMixedEndpointParentInteraction (fun _ ↦ 1) A₀ A₁ γ =
      jointMixedEndpointParentInteraction A₀ A₁ γ := by
  simp [weightedJointMixedEndpointParentInteraction, jointMixedEndpointParentInteraction]

/-- Euclidean linear operator of `weightedJointMixedEndpointParentInteraction`. -/
theorem toEuclideanLin_weightedJointMixedEndpointParentInteraction (γ : ℝ) :
    Matrix.toEuclideanLin (weightedJointMixedEndpointParentInteraction w A₀ A₁ γ) =
      (1 - (blockInsertedBoundaryMap (weightedJointMixedEndpointBase w A₀ A₁)
        (fun x ↦ bondInterpolationMatrix (D₀ x) (D₁ x) γ) 2).range.starProjection).toLinearMap :=
  LinearEquiv.apply_symm_apply _ _

/-- Positive semidefiniteness of `weightedJointMixedEndpointParentInteraction` at every `γ : ℝ`. -/
theorem posSemidef_weightedJointMixedEndpointParentInteraction (γ : ℝ) :
    (weightedJointMixedEndpointParentInteraction w A₀ A₁ γ).PosSemidef := by
  rw [← Matrix.isPositive_toEuclideanLin_iff,
    toEuclideanLin_weightedJointMixedEndpointParentInteraction]
  let S := (blockInsertedBoundaryMap (weightedJointMixedEndpointBase w A₀ A₁)
    (fun x ↦ bondInterpolationMatrix (D₀ x) (D₁ x) γ) 2).range
  exact (show (1 - S.starProjection.toLinearMap).IsSymmetricProjection from
    ⟨(Submodule.isSymmetricProjection_starProjection S).isIdempotentElem.one_sub,
      LinearMap.IsSymmetric.id.sub
        (Submodule.isSymmetricProjection_starProjection S).isSymmetric⟩).isPositive

/-- Diagonal `L`-site physical weight-scaling operator `S_w^{\otimes L}` on Hilbert space. -/
def jointWeightScaleCLM (L : ℕ) :
    EuclideanSpace ℂ (Cfg (jointMixedPhysicalDim d₀ d₁ D₀ D₁) L) →L[ℂ]
      EuclideanSpace ℂ (Cfg (jointMixedPhysicalDim d₀ d₁ D₀ D₁) L) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 fun σ ↦
        (∏ t : Fin L, jointPhysInvSqrtWeight w (σ t)) * v σ
      map_add' := fun u v ↦ by apply PiLp.ext; intro σ; simp [mul_add]
      map_smul' := fun c v ↦ by apply PiLp.ext; intro σ; simp; ring }

/-- Pointwise evaluation of the diagonal physical weight-scaling operator `jointWeightScaleCLM`. -/
@[simp] theorem jointWeightScaleCLM_apply (L : ℕ)
    (v : EuclideanSpace ℂ (Cfg (jointMixedPhysicalDim d₀ d₁ D₀ D₁) L))
    (σ : Cfg (jointMixedPhysicalDim d₀ d₁ D₀ D₁) L) :
    jointWeightScaleCLM w L v σ = (∏ t : Fin L, jointPhysInvSqrtWeight w (σ t)) * v σ := rfl

/-- `jointWeightScaleCLM w L` is injective for positive block weights `w`. -/
theorem jointWeightScaleCLM_injective {w : Fin s → ℝ} (hw : ∀ x, 0 < w x) (L : ℕ) :
    Function.Injective (jointWeightScaleCLM (d₀ := d₀) (d₁ := d₁) (D₀ := D₀) (D₁ := D₁) w L) := by
  intro u v huv; apply PiLp.ext; intro σ
  exact mul_left_cancel₀
    (Finset.prod_ne_zero_iff.mpr fun t _ ↦ jointPhysInvSqrtWeight_ne_zero hw (σ t))
    (congrArg (fun f : EuclideanSpace ℂ _ ↦ f σ) huv)

end Definitions

section ScalingAndContinuity

private theorem evalWord_smul {d D : ℕ} (c : Fin d → ℂ) (B : MPSTensor d D) (l : List (Fin d)) :
    Kraus.evalWord (fun p ↦ c p • B p) l = (l.map c).prod • Kraus.evalWord B l := by
  induction l with
  | nil => simp [Kraus.evalWord_nil]
  | cons p l ih =>
    rw [Kraus.evalWord_cons, Kraus.evalWord_cons, ih, List.map_cons, List.prod_cons,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul]

private theorem insertedEvalWord_smul {d D : ℕ} (c : Fin d → ℂ) (B : MPSTensor d D)
    (W : Matrix (Fin D) (Fin D) ℂ) (l : List (Fin d)) :
    insertedEvalWord (fun p ↦ c p • B p) W l = (l.map c).prod • insertedEvalWord B W l := by
  cases l with
  | nil => simp [insertedEvalWord_nil]
  | cons p l =>
    simp only [insertedEvalWord, List.map_cons, List.prod_cons]
    have hmul : (fun j ↦ W * (c j • B j)) = fun j ↦ c j • (W * B j) :=
      funext fun j ↦ Matrix.mul_smul W (c j) (B j)
    rw [hmul, evalWord_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]

private theorem mpv_weighted_factor (w : Fin s → ℝ)
    (A₀ : (x : Fin s) → MPSTensor d₀ (D₀ x)) (A₁ : (x : Fin s) → MPSTensor d₁ (D₁ x))
    (γ : ℝ) (x : Fin s) {N : ℕ} (σ : Cfg (jointMixedPhysicalDim d₀ d₁ D₀ D₁) N) :
    mpv (weightedJointMixedEndpointInterpolation w A₀ A₁ γ x) σ =
      (∏ t : Fin N, jointPhysInvSqrtWeight w (σ t)) *
        mpv (jointMixedEndpointInterpolation A₀ A₁ γ x) σ := by
  rw [mpv_eq, mpv_eq, coeff_eq, coeff_eq]
  change Matrix.trace (Kraus.evalWord
    (fun p ↦ jointPhysInvSqrtWeight w p • jointMixedEndpointInterpolation A₀ A₁ γ x p)
    (List.ofFn σ)) = _
  rw [evalWord_smul, List.map_ofFn, List.prod_ofFn, Matrix.trace_smul, smul_eq_mul]; rfl

/-- **`S_w^{\otimes L}` factorization of `blockInsertedBoundaryMap`:** the weighted inserted
boundary map factors through `jointWeightScaleCLM w L`. Source: GLM23, arXiv:2203.12563v3,
Section 5. -/
theorem blockInsertedBoundaryMap_weightedJointMixedEndpointBase (w : Fin s → ℝ)
    (A₀ : (x : Fin s) → MPSTensor d₀ (D₀ x)) (A₁ : (x : Fin s) → MPSTensor d₁ (D₁ x))
    (W : (x : Fin s) → Matrix (Fin (D₀ x + D₁ x)) (Fin (D₀ x + D₁ x)) ℂ) (L : ℕ) :
    blockInsertedBoundaryMap (weightedJointMixedEndpointBase w A₀ A₁) W L =
      (jointWeightScaleCLM w L).comp
        (blockInsertedBoundaryMap (jointMixedEndpointBase A₀ A₁) W L) := by
  apply ContinuousLinearMap.ext; intro v; apply PiLp.ext; intro σ
  simp only [ContinuousLinearMap.comp_apply, jointWeightScaleCLM_apply]
  change (blockInsertedGroundSpaceMap (weightedJointMixedEndpointBase w A₀ A₁) W L
      (blockBoundaryEquiv v)) σ =
    (∏ t : Fin L, jointPhysInvSqrtWeight w (σ t)) *
      (blockInsertedGroundSpaceMap (jointMixedEndpointBase A₀ A₁) W L
        (blockBoundaryEquiv v)) σ
  simp only [blockInsertedGroundSpaceMap_apply, Finset.sum_apply, insertedGroundSpaceMap_apply,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  change Matrix.trace (insertedEvalWord
      (fun p ↦ jointPhysInvSqrtWeight w p • jointMixedEndpointBase A₀ A₁ x p) (W x) (List.ofFn σ) *
      blockBoundaryEquiv v x) = _
  rw [insertedEvalWord_smul, List.map_ofFn, List.prod_ofFn, Matrix.smul_mul, Matrix.trace_smul,
    smul_eq_mul]; rfl

/-- **`S_w^{\otimes N}` factorization of `blockPeriodicMpvMapES`:** for every `γ : ℝ` and `N : ℕ`,
the weighted periodic block MPS map equals `jointWeightScaleCLM w N` composed with the unweighted
periodic block MPS map. -/
theorem blockPeriodicMpvMapES_weightedJointMixedEndpointInterpolation (w : Fin s → ℝ)
    (A₀ : (x : Fin s) → MPSTensor d₀ (D₀ x)) (A₁ : (x : Fin s) → MPSTensor d₁ (D₁ x))
    (γ : ℝ) (N : ℕ) :
    blockPeriodicMpvMapES (weightedJointMixedEndpointInterpolation w A₀ A₁ γ) N =
      (jointWeightScaleCLM w N).comp
        (blockPeriodicMpvMapES (jointMixedEndpointInterpolation A₀ A₁ γ) N) := by
  apply ContinuousLinearMap.ext; intro c; apply PiLp.ext; intro σ
  simp only [ContinuousLinearMap.comp_apply, jointWeightScaleCLM_apply, blockPeriodicMpvMapES_apply,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ ↦ by rw [mpv_weighted_factor]; ring

variable {w : Fin s → ℝ}
variable (A₀ : (x : Fin s) → MPSTensor d₀ (D₀ x)) (A₁ : (x : Fin s) → MPSTensor d₁ (D₁ x))

/-- Simultaneous one-site spanning of `weightedJointMixedEndpointBase w A₀ A₁`. -/
theorem wordTupleSpanTop_weightedJointMixedEndpointBase (hw : ∀ x, 0 < w x)
    (h₀ : WordTupleSpanTop A₀ 1) (h₁ : WordTupleSpanTop A₁ 1) :
    WordTupleSpanTop (weightedJointMixedEndpointBase w A₀ A₁) 1 := by
  rw [wordTupleSpanTop_one_iff]
  have hbase := (wordTupleSpanTop_one_iff _).mp
    (wordTupleSpanTop_jointMixedEndpointBase A₀ A₁ h₀ h₁)
  refine top_unique fun M _ ↦ Submodule.span_le.mpr (by
    rintro _ ⟨p, rfl⟩
    have hmem := (Submodule.span ℂ (Set.range fun q ↦ fun x ↦
      weightedJointMixedEndpointBase w A₀ A₁ x q)).smul_mem (jointPhysInvSqrtWeight w p)⁻¹
      (Submodule.subset_span ⟨p, rfl⟩)
    have heq : (jointPhysInvSqrtWeight w p)⁻¹ • (fun x ↦ weightedJointMixedEndpointBase w A₀ A₁ x p)
        = fun x ↦ jointMixedEndpointBase A₀ A₁ x p := funext fun x ↦ by
      simp only [Pi.smul_apply, weightedJointMixedEndpointBase, smul_smul,
        inv_mul_cancel₀ (jointPhysInvSqrtWeight_ne_zero hw p), one_smul]
    rwa [heq] at hmem) (hbase.symm ▸ Submodule.mem_top)

/-- Simultaneous one-site spanning of `weightedJointMixedEndpointInterpolation w A₀ A₁ γ` on
`(0, 1)`. -/
theorem wordTupleSpanTop_weightedJointMixedEndpointInterpolation (hw : ∀ x, 0 < w x)
    (h₀ : WordTupleSpanTop A₀ 1) (h₁ : WordTupleSpanTop A₁ 1)
    {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    WordTupleSpanTop (weightedJointMixedEndpointInterpolation w A₀ A₁ γ) 1 := by
  classical
  choose u hu using fun x : Fin s ↦
    isUnit_bondInterpolationMatrix_of_mem_Ioo (D₀ := D₀ x) (D₁ := D₁ x) hγ
  simpa only [Matrix.one_mul, ← weightedJointMixedEndpointInterpolation_eq_base_mul] using
    wordTupleSpanTop_one_of_mul_mul
      (wordTupleSpanTop_weightedJointMixedEndpointBase A₀ A₁ hw h₀ h₁) (fun _ ↦ Matrix.one_mul 1)
      (fun x ↦ (congrArg (↑(u x)⁻¹ * ·) (hu x)).symm.trans (u x).inv_mul)

/-- Continuity of `weightedJointMixedEndpointInterpolation w A₀ A₁` on `ℝ`. -/
theorem continuous_weightedJointMixedEndpointInterpolation (w : Fin s → ℝ) :
    Continuous (weightedJointMixedEndpointInterpolation w A₀ A₁) :=
  continuous_pi fun x ↦ continuous_pi fun p ↦
    ((continuous_apply p).comp ((continuous_apply x).comp
      (continuous_jointMixedEndpointInterpolation A₀ A₁))).const_smul (jointPhysInvSqrtWeight w p)

/-- Injectivity of the weighted inserted boundary map through both singular endpoints. -/
theorem weightedJointMixedEndpoint_blockInsertedBoundaryMap_injective (hw : ∀ x, 0 < w x)
    (h₀ : WordTupleSpanTop A₀ 1) (h₁ : WordTupleSpanTop A₁ 1)
    (hD₀ : ∀ x, 0 < D₀ x) (hD₁ : ∀ x, 0 < D₁ x) (γ : ℝ) {L : ℕ} (hL : 0 < L) :
    Function.Injective (blockInsertedBoundaryMap (weightedJointMixedEndpointBase w A₀ A₁)
      (fun x ↦ bondInterpolationMatrix (D₀ x) (D₁ x) γ) L) :=
  blockInsertedBoundaryMap_injective _
    (wordTupleSpanTop_weightedJointMixedEndpointBase A₀ A₁ hw h₀ h₁) _
    (fun x ↦ bondInterpolationMatrix_ne_zero (hD₀ x) (hD₁ x) γ) hL

/-- Constant rank `∑ x, (D₀ x + D₁ x)^2` of the weighted extended boundary support on all of `ℝ`. -/
theorem finrank_weightedJointMixedEndpoint_extendedBoundarySupport (hw : ∀ x, 0 < w x)
    (h₀ : WordTupleSpanTop A₀ 1) (h₁ : WordTupleSpanTop A₁ 1)
    (hD₀ : ∀ x, 0 < D₀ x) (hD₁ : ∀ x, 0 < D₁ x) (γ : ℝ) {L : ℕ} (hL : 0 < L) :
    Module.finrank ℂ (blockInsertedBoundaryMap (weightedJointMixedEndpointBase w A₀ A₁)
      (fun x ↦ bondInterpolationMatrix (D₀ x) (D₁ x) γ) L).range =
        ∑ x, (D₀ x + D₁ x) * (D₀ x + D₁ x) :=
  finrank_range_blockInsertedBoundaryMap _
    (wordTupleSpanTop_weightedJointMixedEndpointBase A₀ A₁ hw h₀ h₁) _
    (fun x ↦ bondInterpolationMatrix_ne_zero (hD₀ x) (hD₁ x) γ) hL

/-- Continuity of `weightedJointMixedEndpointParentInteraction w A₀ A₁` on all of `ℝ`.
Source: GLM23, arXiv:2203.12563v3, Section 5, lines 1690–1777. -/
theorem continuous_weightedJointMixedEndpointParentInteraction (hw : ∀ x, 0 < w x)
    (h₀ : WordTupleSpanTop A₀ 1) (h₁ : WordTupleSpanTop A₁ 1)
    (hD₀ : ∀ x, 0 < D₀ x) (hD₁ : ∀ x, 0 < D₁ x) :
    Continuous fun γ : ℝ ↦ weightedJointMixedEndpointParentInteraction w A₀ A₁ γ := by
  have hP := ContinuousLinearMap.continuous_injectiveRangeProjector
    (fun γ : ℝ ↦ blockInsertedBoundaryMap (weightedJointMixedEndpointBase w A₀ A₁)
      (fun x ↦ bondInterpolationMatrix (D₀ x) (D₁ x) γ) 2)
    (continuous_blockInsertedBoundaryMap_family (fun _ ↦ weightedJointMixedEndpointBase w A₀ A₁)
      (fun _ ↦ continuous_const) _
      (fun x ↦ continuous_bondInterpolationMatrix (D₀ x) (D₁ x)) 2)
    (fun γ ↦ weightedJointMixedEndpoint_blockInsertedBoundaryMap_injective A₀ A₁ hw h₀ h₁ hD₀ hD₁
      γ (by decide))
  simp only [ContinuousLinearMap.injectiveRangeProjector_eq_starProjection] at hP
  exact continuous_of_toEuclideanLin_eq_one_sub hP fun γ ↦
    toEuclideanLin_weightedJointMixedEndpointParentInteraction w A₀ A₁ γ

/-- On `(0, 1)`, `weightedJointMixedEndpointParentInteraction w A₀ A₁ γ` equals the canonical
two-site parent interaction of `toTensorFromBlocks (fun _ ↦ 1) (A_w(γ))`.
Source: GLM23, arXiv:2203.12563v3, Section 5, lines 1690–1777. -/
theorem weightedJointMixedEndpointParentInteraction_eq_toMatrix'_parentInteraction (w : Fin s → ℝ)
    {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    weightedJointMixedEndpointParentInteraction w A₀ A₁ γ =
      LinearMap.toMatrix' (parentInteraction
        (toTensorFromBlocks (μ := fun _ ↦ 1)
          (weightedJointMixedEndpointInterpolation w A₀ A₁ γ)) 2) := by
  apply Matrix.toEuclideanLin.injective
  rw [toEuclideanLin_weightedJointMixedEndpointParentInteraction,
    toEuclideanLin_toMatrix'_parentInteraction, Submodule.starProjection_orthogonal']
  congr 2
  have hrange : (blockInsertedBoundaryMap (weightedJointMixedEndpointBase w A₀ A₁)
      (fun x ↦ bondInterpolationMatrix (D₀ x) (D₁ x) γ) 2).range =
      ((blockInsertedGroundSpaceMap (weightedJointMixedEndpointBase w A₀ A₁)
        (fun x ↦ bondInterpolationMatrix (D₀ x) (D₁ x) γ) 2).range).map
        (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap := by
    ext v; exact ⟨fun ⟨u, hu⟩ ↦ ⟨_, ⟨blockBoundaryEquiv u, rfl⟩, hu⟩,
      fun ⟨_, ⟨X, rfl⟩, hv⟩ ↦ ⟨blockBoundaryEquiv.symm X, hv⟩⟩
  have hgt : (blockInsertedGroundSpaceMap (weightedJointMixedEndpointBase w A₀ A₁)
      (fun x ↦ bondInterpolationMatrix (D₀ x) (D₁ x) γ) 2).range =
      ⨆ x, groundSpace (weightedJointMixedEndpointInterpolation w A₀ A₁ γ x) 2 := by
    rw [range_blockInsertedGroundSpaceMap_eq_of_isUnit _ _
      (fun x ↦ isUnit_bondInterpolationMatrix_of_mem_Ioo hγ) (by decide),
      show (fun x p ↦ weightedJointMixedEndpointBase w A₀ A₁ x p *
        bondInterpolationMatrix (D₀ x) (D₁ x) γ) =
        weightedJointMixedEndpointInterpolation w A₀ A₁ γ from
        funext fun x ↦ funext fun p ↦ (weightedJointMixedEndpointInterpolation_eq_base_mul ..).symm]
    exact range_blockGroundSpaceMap _ 2
  rw [hrange, hgt, map_groundSpace_toTensorFromBlocks_eq_iSup _ _ (fun _ ↦ one_ne_zero),
    Submodule.map_iSup]

end ScalingAndContinuity

section EndpointEquality

private theorem range_blockInsertedBoundaryMap_eq_of_endpoint_scale {d : ℕ} {dim : Fin s → ℕ}
    {B B' : (x : Fin s) → MPSTensor d (dim x)}
    {M R : (x : Fin s) → Matrix (Fin (dim x)) (Fin (dim x)) ℂ}
    (hLeft : ∀ x p, B' x p * M x = R x * B x p * M x)
    (hRight : ∀ x p, M x * B' x p = M x * B x p * R x)
    (hRM : ∀ x, R x * M x = M x) (hR : ∀ x, IsUnit (R x)) {L : ℕ} (hL : 2 ≤ L) :
    (blockInsertedBoundaryMap B' M L).range = (blockInsertedBoundaryMap B M L).range := by
  classical
  have hTail (x : Fin s) : ∀ (p : Fin d) (t : List (Fin d)),
      Kraus.evalWord (fun j ↦ M x * B' x j) (p :: t) =
        Kraus.evalWord (fun j ↦ M x * B x j) (p :: t) * R x := fun p t ↦ by
    induction t generalizing p with
    | nil => simpa only [Kraus.evalWord_cons, Kraus.evalWord_nil, Matrix.mul_one] using hRight x p
    | cons q t ih =>
      rw [Kraus.evalWord_cons, ih q, Kraus.evalWord_cons, Kraus.evalWord_cons, Kraus.evalWord_cons]
      have hMid : M x * B' x p * M x = M x * B x p * M x := by
        rw [hRight x p, Matrix.mul_assoc, hRM x]
      simp only [← Matrix.mul_assoc]; rw [hMid]
  have hWord (x : Fin s) (l : List (Fin d)) (hl : 2 ≤ l.length) :
      insertedEvalWord (B' x) (M x) l = R x * insertedEvalWord (B x) (M x) l * R x := by
    match l with
    | [] | [_] => simp at hl
    | p₀ :: p₁ :: t =>
      simp only [insertedEvalWord]; rw [hTail x p₁ t, Kraus.evalWord_cons]
      simp only [← Matrix.mul_assoc]; rw [hLeft x p₀]
  have hMap (X : (x : Fin s) → Matrix (Fin (dim x)) (Fin (dim x)) ℂ) :
      blockInsertedGroundSpaceMap B' M L X =
        blockInsertedGroundSpaceMap B M L (fun x ↦ R x * X x * R x) := by
    ext σ; simp only [blockInsertedGroundSpaceMap_apply, Finset.sum_apply,
      insertedGroundSpaceMap_apply]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [hWord x (List.ofFn σ) (by simpa using hL), Matrix.mul_assoc (R x), Matrix.mul_assoc (R x),
      Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  choose u hu using hR; ext v
  rw [mem_range_blockInsertedBoundaryMap_iff, mem_range_blockInsertedBoundaryMap_iff]
  constructor
  · rintro ⟨X, hX⟩; exact ⟨fun x ↦ R x * X x * R x, (hMap X).symm.trans hX⟩
  · rintro ⟨Y, hY⟩
    refine ⟨fun x ↦ (↑((u x)⁻¹) : Matrix (Fin (dim x)) (Fin (dim x)) ℂ) * Y x *
      (↑((u x)⁻¹) : Matrix (Fin (dim x)) (Fin (dim x)) ℂ), ?_⟩
    rw [hMap]; convert hY using 2; funext x
    rw [← hu x, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel,
      Units.val_one, Matrix.one_mul, Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel,
      Units.val_one, Matrix.mul_one]

private def endpointBondScale (side : Bool) (w : Fin s → ℝ) (x : Fin s) :
    Matrix (Fin (D₀ x + D₁ x)) (Fin (D₀ x + D₁ x)) ℂ :=
  Matrix.diagonal fun i ↦ if (finSumFinEquiv.symm i).isRight = side then 1
    else (((Real.sqrt (w x))⁻¹ : ℝ) : ℂ)

private theorem jointPhysInvSqrtWeight_of_base_ne_zero (w : Fin s → ℝ)
    (A₀ : (x : Fin s) → MPSTensor d₀ (D₀ x)) (A₁ : (x : Fin s) → MPSTensor d₁ (D₁ x))
    (x : Fin s) (p : Fin (jointMixedPhysicalDim d₀ d₁ D₀ D₁)) (i j : Fin (D₀ x) ⊕ Fin (D₁ x))
    (h : jointMixedEndpointBase A₀ A₁ x p (finSumFinEquiv i) (finSumFinEquiv j) ≠ 0) :
    jointPhysInvSqrtWeight w p =
      if i.isRight = j.isRight then 1 else (((Real.sqrt (w x))⁻¹ : ℝ) : ℂ) := by
  obtain ⟨q, rfl⟩ := (Fintype.equivFin (JointMixedPhysical d₀ d₁ D₀ D₁)).surjective p
  simp only [jointMixedEndpointBase, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_apply_apply] at h
  simp only [jointPhysInvSqrtWeight, Equiv.symm_apply_apply]
  rcases q with q₀ | ⟨y, a, b⟩ | ⟨y, a, b⟩ | q₁
  · cases i <;> cases j <;> simp [jointMixedEndpointLetter, jointPhysWeight] at h ⊢
  · by_cases hxy : x = y
    · subst hxy; cases i <;> cases j <;> simp [jointMixedEndpointLetter, jointPhysWeight] at h ⊢
    · simp [jointMixedEndpointLetter, Pi.single_eq_of_ne hxy] at h
  · by_cases hxy : x = y
    · subst hxy; cases i <;> cases j <;> simp [jointMixedEndpointLetter, jointPhysWeight] at h ⊢
    · simp [jointMixedEndpointLetter, Pi.single_eq_of_ne hxy] at h
  · cases i <;> cases j <;> simp [jointMixedEndpointLetter, jointPhysWeight] at h ⊢

variable (A₀ : (x : Fin s) → MPSTensor d₀ (D₀ x)) (A₁ : (x : Fin s) → MPSTensor d₁ (D₁ x))

/-- **Verbatim endpoint boundary-range equality at `γ = 0` and `γ = 1`:** for every `L ≥ 2`, the
weighted and unweighted `L`-site extended boundary ranges at `γ = 0` (and at `γ = 1`) are
literally identical. Source: GLM23, arXiv:2203.12563v3, Section 5. -/
theorem range_blockInsertedBoundaryMap_weightedJointMixedEndpoint_endpoints {w : Fin s → ℝ}
    (hw : ∀ x, 0 < w x) {γ : ℝ} (hγ : γ = 0 ∨ γ = 1) {L : ℕ} (hL : 2 ≤ L) :
    (blockInsertedBoundaryMap (weightedJointMixedEndpointBase w A₀ A₁)
      (fun x ↦ bondInterpolationMatrix (D₀ x) (D₁ x) γ) L).range =
    (blockInsertedBoundaryMap (jointMixedEndpointBase A₀ A₁)
      (fun x ↦ bondInterpolationMatrix (D₀ x) (D₁ x) γ) L).range := by
  let side : Bool := decide (γ = 1)
  have hγ' : (γ = 0 ∧ side = false) ∨ (γ = 1 ∧ side = true) := by
    rcases hγ with rfl | rfl <;> simp [side]
  have hM (x : Fin s) (k : Fin (D₀ x) ⊕ Fin (D₁ x)) :
      bondInterpolationWeight (D₀ x) (D₁ x) γ (finSumFinEquiv k) =
        if k.isRight = side then 1 else 0 := by
    rcases hγ' with ⟨rfl, hs⟩ | ⟨rfl, hs⟩ <;> cases k <;> simp [hs, bondInterpolationWeight]
  refine range_blockInsertedBoundaryMap_eq_of_endpoint_scale
    (R := fun x ↦ endpointBondScale (D₀ := D₀) (D₁ := D₁) side w x) ?_ ?_ ?_ ?_ hL
  · intro x p; ext i j
    obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i; obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
    simp only [weightedJointMixedEndpointBase, endpointBondScale, bondInterpolationMatrix,
      Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply, Equiv.symm_apply_apply,
      smul_eq_mul, hM]
    by_cases h0 : jointMixedEndpointBase A₀ A₁ x p (finSumFinEquiv i) (finSumFinEquiv j) = 0
    · simp [h0]
    · rw [jointPhysInvSqrtWeight_of_base_ne_zero w A₀ A₁ x p i j h0]
      by_cases hj : j.isRight = side <;> simp [hj]
  · intro x p; ext i j
    obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i; obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
    simp only [weightedJointMixedEndpointBase, endpointBondScale, bondInterpolationMatrix,
      Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply, Equiv.symm_apply_apply,
      smul_eq_mul, hM]
    by_cases h0 : jointMixedEndpointBase A₀ A₁ x p (finSumFinEquiv i) (finSumFinEquiv j) = 0
    · simp [h0]
    · rw [jointPhysInvSqrtWeight_of_base_ne_zero w A₀ A₁ x p i j h0]
      by_cases hi : i.isRight = side <;> simp [hi, eq_comm, mul_comm]
  · intro x
    rw [endpointBondScale, bondInterpolationMatrix, Matrix.diagonal_mul_diagonal]
    congr 1; funext i; obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
    by_cases h : i.isRight = side <;> simp [hM, h]
  · intro x
    refine Matrix.isUnit_diagonal.mpr (Pi.isUnit_iff.mpr fun i ↦ isUnit_iff_ne_zero.mpr ?_)
    split_ifs
    · exact one_ne_zero
    · exact Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_pos.mpr (hw x)).ne')

/-- **Verbatim endpoint parent equality at `γ = 0`:** `h_w(0) = h(0)`.
Source: GLM23, arXiv:2203.12563v3, Section 5. -/
theorem weightedJointMixedEndpointParentInteraction_zero {w : Fin s → ℝ} (hw : ∀ x, 0 < w x) :
    weightedJointMixedEndpointParentInteraction w A₀ A₁ 0 =
      jointMixedEndpointParentInteraction A₀ A₁ 0 :=
  Matrix.toEuclideanLin.injective <| by
    rw [toEuclideanLin_weightedJointMixedEndpointParentInteraction,
      toEuclideanLin_jointMixedEndpointParentInteraction,
      range_blockInsertedBoundaryMap_weightedJointMixedEndpoint_endpoints
        A₀ A₁ hw (.inl rfl) le_rfl]

/-- **Verbatim endpoint parent equality at `γ = 1`:** `h_w(1) = h(1)`.
Source: GLM23, arXiv:2203.12563v3, Section 5. -/
theorem weightedJointMixedEndpointParentInteraction_one {w : Fin s → ℝ} (hw : ∀ x, 0 < w x) :
    weightedJointMixedEndpointParentInteraction w A₀ A₁ 1 =
      jointMixedEndpointParentInteraction A₀ A₁ 1 :=
  Matrix.toEuclideanLin.injective <| by
    rw [toEuclideanLin_weightedJointMixedEndpointParentInteraction,
      toEuclideanLin_jointMixedEndpointParentInteraction,
      range_blockInsertedBoundaryMap_weightedJointMixedEndpoint_endpoints
        A₀ A₁ hw (.inr rfl) le_rfl]

private theorem mpv_jointMixedEndpointLeftTensor_eq_zero_of_exists_not_inl
    {a₀ a₁ : ℕ} {E₀ E₁ : Fin s → ℕ} (B₀ : (x : Fin s) → MPSTensor a₀ (E₀ x)) (x : Fin s) {N : ℕ}
    (σ : Cfg (jointMixedPhysicalDim a₀ a₁ E₀ E₁) N)
    (h : ∃ t : Fin N, ¬ ((Fintype.equivFin (JointMixedPhysical a₀ a₁ E₀ E₁)).symm (σ t)).isLeft) :
    mpv (jointMixedEndpointLeftTensor B₀ a₁ E₁ x) σ = 0 := by
  have hzero : ∀ l : List (Fin (jointMixedPhysicalDim a₀ a₁ E₀ E₁)),
      (∃ p ∈ l, ¬ ((Fintype.equivFin (JointMixedPhysical a₀ a₁ E₀ E₁)).symm p).isLeft) →
      Kraus.evalWord (jointMixedEndpointLeftTensor B₀ a₁ E₁ x) l = 0 := fun l ↦ by
    induction l with
    | nil => rintro ⟨_, hm, _⟩; simp at hm
    | cons p l ih =>
      rintro ⟨q, hm, hq⟩; rw [Kraus.evalWord_cons]
      rcases List.mem_cons.mp hm with rfl | hml
      · rw [show jointMixedEndpointLeftTensor B₀ a₁ E₁ x q = 0 by
          unfold jointMixedEndpointLeftTensor
          cases hsym : (Fintype.equivFin (JointMixedPhysical a₀ a₁ E₀ E₁)).symm q
          · simp [hsym] at hq
          · rfl, Matrix.zero_mul]
      · rw [ih ⟨q, hml, hq⟩, Matrix.mul_zero]
  rcases h with ⟨t, ht⟩
  rw [mpv_eq, coeff_eq, hzero (List.ofFn σ) ⟨σ t, List.mem_ofFn.mpr ⟨t, rfl⟩, ht⟩,
    Matrix.trace_zero]

/-- Verbatim equality of the weighted and unweighted periodic MPS vectors at `γ = 0`. -/
theorem mpv_weightedJointMixedEndpointInterpolation_zero (w : Fin s → ℝ)
    (x : Fin s) {N : ℕ} (hN : 0 < N) :
    (mpv (weightedJointMixedEndpointInterpolation w A₀ A₁ 0 x) :
      NSiteSpace (Fin (jointMixedPhysicalDim d₀ d₁ D₀ D₁)) N) =
        mpv (jointMixedEndpointInterpolation A₀ A₁ 0 x) := by
  funext σ; rw [mpv_weighted_factor]
  by_cases hall : ∀ t : Fin N,
      ((Fintype.equivFin (JointMixedPhysical d₀ d₁ D₀ D₁)).symm (σ t)).isLeft
  · rw [Finset.prod_eq_one fun t _ ↦ by
      have ht := hall t; simp only [jointPhysInvSqrtWeight]
      cases hsym : (Fintype.equivFin (JointMixedPhysical d₀ d₁ D₀ D₁)).symm (σ t)
      · simp [jointPhysWeight]
      · simp [hsym] at ht, one_mul]
  · push Not at hall
    rw [mpv_jointMixedEndpointInterpolation_zero A₀ A₁ x hN,
      mpv_jointMixedEndpointLeftTensor_eq_zero_of_exists_not_inl A₀ x σ hall, mul_zero]

/-- Verbatim equality of the weighted and unweighted periodic MPS vectors at `γ = 1`. -/
theorem mpv_weightedJointMixedEndpointInterpolation_one (w : Fin s → ℝ)
    (x : Fin s) {N : ℕ} (hN : 0 < N) :
    (mpv (weightedJointMixedEndpointInterpolation w A₀ A₁ 1 x) :
      NSiteSpace (Fin (jointMixedPhysicalDim d₀ d₁ D₀ D₁)) N) =
        mpv (jointMixedEndpointInterpolation A₀ A₁ 1 x) := by
  funext σ; rw [mpv_weighted_factor]
  let σ' : Cfg (jointMixedPhysicalDim d₁ d₀ D₁ D₀) N :=
    fun t ↦ jointMixedEndpointPhysicalSwap d₀ d₁ D₀ D₁ (σ t)
  by_cases hall : ∀ t : Fin N,
      ((Fintype.equivFin (JointMixedPhysical d₁ d₀ D₁ D₀)).symm (σ' t)).isLeft
  · rw [Finset.prod_eq_one fun t _ ↦ by
      have ht := hall t
      simp only [σ', jointMixedEndpointPhysicalSwap, Equiv.trans_apply,
        Equiv.symm_apply_apply] at ht
      simp only [jointPhysInvSqrtWeight]
      rcases hsym : (Fintype.equivFin (JointMixedPhysical d₀ d₁ D₀ D₁)).symm (σ t) with
        _ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | _
      · simp [hsym, jointMixedPhysicalSwap] at ht
      · simp [hsym, jointMixedPhysicalSwap] at ht
      · simp [hsym, jointMixedPhysicalSwap] at ht
      · simp [jointPhysWeight], one_mul]
  · push Not at hall
    have h0 : mpv (jointMixedEndpointInterpolation A₀ A₁ 1 x) σ = 0 := by
      have hsw := mpv_jointMixedEndpointInterpolation_reflect_swap A₀ A₁ 1 x σ
      rw [sub_self, mpv_jointMixedEndpointInterpolation_zero A₁ A₀ x hN] at hsw
      rw [← hsw]; exact mpv_jointMixedEndpointLeftTensor_eq_zero_of_exists_not_inl A₁ x σ' hall
    rw [h0, mul_zero]

/-- Common uniform open-chain spectral gap at both endpoints `γ = 0, 1` for
`weightedJointMixedEndpointParentInteraction`, transferred verbatim from the unweighted path. -/
theorem exists_uniform_weightedJointMixedEndpoint_open_endpoints_gap {w : Fin s → ℝ}
    (hw : ∀ x, 0 < w x) (h₀ : WordTupleSpanTop A₀ 1) (h₁ : WordTupleSpanTop A₁ 1)
    (hD₀ : ∀ x, 0 < D₀ x) (hD₁ : ∀ x, 0 < D₁ x) :
    ∃ W : ℕ, 3 ≤ W ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ γ : ℝ, γ = 0 ∨ γ = 1 → ∀ N : ℕ, W ≤ N →
        ∀ μ : ℂ, Module.End.HasEigenvalue (Matrix.toEuclideanLin (chainTranslates 2 N
          (weightedJointMixedEndpointParentInteraction w A₀ A₁ γ)).hamiltonian) μ →
          μ = 0 ∨ (δ : ℂ) ≤ μ := by
  obtain ⟨W, hW, δ, hδ, hGap⟩ :=
    exists_uniform_jointMixedEndpoint_open_endpoints_gap A₀ A₁ h₀ h₁ hD₀ hD₁
  refine ⟨W, hW, δ, hδ, ?_⟩
  rintro γ (rfl | rfl) N hWN
  · rw [weightedJointMixedEndpointParentInteraction_zero A₀ A₁ hw]
    exact hGap 0 (.inl rfl) N hWN
  · rw [weightedJointMixedEndpointParentInteraction_one A₀ A₁ hw]
    exact hGap 1 (.inr rfl) N hWN

/-- Common uniform periodic spectral gap at both endpoints `γ = 0, 1` for
`weightedJointMixedEndpointParentInteraction`, transferred verbatim from the unweighted path. -/
theorem exists_uniform_weightedJointMixedEndpoint_periodic_endpoints_gap {w : Fin s → ℝ}
    (hw : ∀ x, 0 < w x) (h₀ : WordTupleSpanTop A₀ 1) (h₁ : WordTupleSpanTop A₁ 1)
    (hD₀ : ∀ x, 0 < D₀ x) (hD₁ : ∀ x, 0 < D₁ x) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ γ : ℝ, γ = 0 ∨ γ = 1 → ∀ (N : ℕ) (hN : 2 ≤ N),
      haveI : NeZero N := ⟨by omega⟩;
      ∀ μ : ℂ, Module.End.HasEigenvalue (Matrix.toEuclideanLin (translationInvariant N
        (weightedJointMixedEndpointParentInteraction w A₀ A₁ γ)).hamiltonian) μ →
        μ = 0 ∨ (δ : ℂ) ≤ μ := by
  obtain ⟨δ, hδ, hGap⟩ :=
    exists_uniform_jointMixedEndpoint_periodic_endpoints_gap A₀ A₁ h₀ h₁ hD₀ hD₁
  refine ⟨δ, hδ, ?_⟩
  rintro γ (rfl | rfl) N hN
  · rw [weightedJointMixedEndpointParentInteraction_zero A₀ A₁ hw]
    exact hGap 0 (.inl rfl) N hN
  · rw [weightedJointMixedEndpointParentInteraction_one A₀ A₁ hw]
    exact hGap 1 (.inr rfl) N hN

end EndpointEquality

section GroundSpaceAndUniformGap

variable {w : Fin s → ℝ}
variable (A₀ : (x : Fin s) → MPSTensor d₀ (D₀ x)) (A₁ : (x : Fin s) → MPSTensor d₁ (D₁ x))

/-- Injectivity of `blockPeriodicMpvMapES` for the weighted joint mixed path on `[0, 1]` and
every ring length `N ≥ 1`. Source: GLM23, arXiv:2203.12563v3, Section 5, lines 1695–1777. -/
theorem blockPeriodicMpvMapES_weightedJointMixedEndpointInterpolation_injective (hw : ∀ x, 0 < w x)
    (h₀ : WordTupleSpanTop A₀ 1) (h₁ : WordTupleSpanTop A₁ 1)
    (hD₀ : ∀ x, 0 < D₀ x) (hD₁ : ∀ x, 0 < D₁ x) (γ : unitInterval) {N : ℕ} (hN : 1 ≤ N) :
    Function.Injective
      (blockPeriodicMpvMapES (weightedJointMixedEndpointInterpolation w A₀ A₁ γ) N) := by
  rw [blockPeriodicMpvMapES_weightedJointMixedEndpointInterpolation]
  exact (jointWeightScaleCLM_injective hw N).comp
    (blockPeriodicMpvMapES_jointMixedEndpointInterpolation_injective A₀ A₁ h₀ h₁ hD₀ hD₁ γ hN)

/-- Linear independence of the weighted periodic block states on `[0, 1]` for all `N ≥ 1`. -/
theorem linearIndependent_mpv_weightedJointMixedEndpointInterpolation (hw : ∀ x, 0 < w x)
    (h₀ : WordTupleSpanTop A₀ 1) (h₁ : WordTupleSpanTop A₁ 1)
    (hD₀ : ∀ x, 0 < D₀ x) (hD₁ : ∀ x, 0 < D₁ x) (γ : unitInterval) {N : ℕ} (hN : 1 ≤ N) :
    LinearIndependent ℂ (fun x : Fin s ↦
      (mpv (weightedJointMixedEndpointInterpolation w A₀ A₁ γ x) :
        NSiteSpace (Fin (jointMixedPhysicalDim d₀ d₁ D₀ D₁)) N)) := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  have hzero : blockPeriodicMpvMapES (weightedJointMixedEndpointInterpolation w A₀ A₁ γ) N
      (WithLp.toLp 2 c) = 0 := by
    apply PiLp.ext; intro σ
    simpa only [blockPeriodicMpvMapES_apply, PiLp.zero_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using congrFun hc σ
  have hc0 := blockPeriodicMpvMapES_weightedJointMixedEndpointInterpolation_injective A₀ A₁ hw
    h₀ h₁ hD₀ hD₁ γ hN (hzero.trans (map_zero _).symm)
  exact fun x ↦ congrArg (fun v : EuclideanSpace ℂ (Fin s) ↦ v x) hc0

/-- **Exact periodic ground space of the weighted joint mixed parent Hamiltonian across `[0, 1]`**
for every ring length `N ≥ 2`. Source: GLM23, arXiv:2203.12563v3, Section 5, lines 1690–1777. -/
theorem ker_hamiltonian_translationInvariant_weightedJointMixedEndpointParentInteraction
    (hw : ∀ x, 0 < w x) (h₀ : WordTupleSpanTop A₀ 1) (h₁ : WordTupleSpanTop A₁ 1)
    (hD₀ : ∀ x, 0 < D₀ x) (hD₁ : ∀ x, 0 < D₁ x) (γ : unitInterval) {N : ℕ} (hN : 2 ≤ N) :
    haveI : NeZero N := ⟨by omega⟩;
    LinearMap.ker (Matrix.toEuclideanLin (translationInvariant N
      (weightedJointMixedEndpointParentInteraction w A₀ A₁ γ)).hamiltonian) =
      (blockPeriodicMpvMapES (weightedJointMixedEndpointInterpolation w A₀ A₁ γ) N).range := by
  have : NeZero N := ⟨by omega⟩
  by_cases hend : (γ : ℝ) = 0 ∨ (γ : ℝ) = 1
  · have hEqMpv : blockPeriodicMpvMapES (weightedJointMixedEndpointInterpolation w A₀ A₁ γ) N =
        blockPeriodicMpvMapES (jointMixedEndpointInterpolation A₀ A₁ γ) N :=
      ContinuousLinearMap.ext fun c ↦ PiLp.ext fun σ ↦ by
        simp only [blockPeriodicMpvMapES_apply]
        exact Finset.sum_congr rfl fun x _ ↦ by
          rcases hend with h0 | h1
          · rw [h0, mpv_weightedJointMixedEndpointInterpolation_zero A₀ A₁ w x (by omega)]
          · rw [h1, mpv_weightedJointMixedEndpointInterpolation_one A₀ A₁ w x (by omega)]
    rw [hEqMpv]
    rcases hend with h0 | h1
    · rw [h0, weightedJointMixedEndpointParentInteraction_zero A₀ A₁ hw]
      exact jointMixedEndpoint_periodic_groundSpace_endpoints_eq_actual A₀ A₁ h₀ h₁ hD₀ hD₁
        0 (.inl rfl) hN
    · rw [h1, weightedJointMixedEndpointParentInteraction_one A₀ A₁ hw]
      exact jointMixedEndpoint_periodic_groundSpace_endpoints_eq_actual A₀ A₁ h₀ h₁ hD₀ hD₁
        1 (.inr rfl) hN
  · have hIoo := mem_Ioo_of_not_endpoint hend
    rw [weightedJointMixedEndpointParentInteraction_eq_toMatrix'_parentInteraction A₀ A₁ w hIoo]
    by_cases hd : jointMixedPhysicalDim d₀ d₁ D₀ D₁ = 0
    · ext v; have hv0 : v = 0 := PiLp.ext fun σ ↦ Fin.elim0 (hd ▸ σ ⟨0, by omega⟩)
      subst hv0; simp
    · have : Nonempty (Fin (jointMixedPhysicalDim d₀ d₁ D₀ D₁)) := ⟨⟨0, Nat.pos_of_ne_zero hd⟩⟩
      have : ∀ x, NeZero (D₀ x + D₁ x) := fun x ↦ ⟨by have := hD₀ x; omega⟩
      exact ker_hamiltonian_parentRingInteraction_toTensorFromBlocks_eq_range_blockPeriodicMpvMapES
        (fun _ ↦ 1) (weightedJointMixedEndpointInterpolation w A₀ A₁ γ) (fun _ ↦ one_ne_zero)
        (by decide : 0 < 1)
        (wordTupleSpanTop_weightedJointMixedEndpointInterpolation A₀ A₁ hw h₀ h₁ hIoo)
        (by decide : 1 + 1 ≤ 2) hN

/-- Continuity of the periodic ground-space orthogonal projector across `[0, 1]` for all `N ≥ 2`. -/
theorem continuous_weightedJointMixedEndpointParentInteraction_groundSpace_starProjection
    (hw : ∀ x, 0 < w x) (h₀ : WordTupleSpanTop A₀ 1) (h₁ : WordTupleSpanTop A₁ 1)
    (hD₀ : ∀ x, 0 < D₀ x) (hD₁ : ∀ x, 0 < D₁ x) {N : ℕ} (hN : 2 ≤ N) :
    haveI : NeZero N := ⟨by omega⟩;
    Continuous fun γ : unitInterval ↦
      (LinearMap.ker (Matrix.toEuclideanLin (translationInvariant N
        (weightedJointMixedEndpointParentInteraction w A₀ A₁ γ)).hamiltonian)).starProjection := by
  have : NeZero N := ⟨by omega⟩
  refine (ContinuousLinearMap.continuous_injectiveRangeProjector
    (fun γ : unitInterval ↦
      blockPeriodicMpvMapES (weightedJointMixedEndpointInterpolation w A₀ A₁ γ) N)
    (continuous_blockPeriodicMpvMapES_family _ (fun x ↦ (continuous_apply x).comp
      ((continuous_weightedJointMixedEndpointInterpolation A₀ A₁ w).comp continuous_subtypeVal)) N)
    (fun γ ↦ blockPeriodicMpvMapES_weightedJointMixedEndpointInterpolation_injective A₀ A₁ hw
      h₀ h₁ hD₀ hD₁ γ (by omega))).congr fun γ ↦ ?_
  rw [ContinuousLinearMap.injectiveRangeProjector_eq_starProjection,
    ker_hamiltonian_translationInvariant_weightedJointMixedEndpointParentInteraction A₀ A₁ hw
      h₀ h₁ hD₀ hD₁ γ hN]

private theorem exists_strict_weightedJointMixedEndpoint_open_window (hw : ∀ x, 0 < w x)
    (h₀ : WordTupleSpanTop A₀ 1) (h₁ : WordTupleSpanTop A₁ 1) (hs : 0 < s)
    (hD₀ : ∀ x, 0 < D₀ x) (hD₁ : ∀ x, 0 < D₁ x) (γ : unitInterval) :
    ∃ m : ℕ, 2 ≤ m ∧ ∃ η : ℝ, 1 < (m : ℝ) * η ∧
      ∀ μ : ℂ, Module.End.HasEigenvalue (Matrix.toEuclideanLin (chainTranslates 2 (m + 1)
          (weightedJointMixedEndpointParentInteraction w A₀ A₁ γ)).hamiltonian) μ →
        μ = 0 ∨ (η : ℂ) ≤ μ := by
  by_cases hend : (γ : ℝ) = 0 ∨ (γ : ℝ) = 1
  · obtain ⟨W, hW, η, hη, hgap⟩ :=
      exists_uniform_weightedJointMixedEndpoint_open_endpoints_gap A₀ A₁ hw h₀ h₁ hD₀ hD₁
    obtain ⟨n, hn⟩ := exists_lt_nsmul hη (1 : ℝ); let m := n + W
    have hnum : 1 < (m : ℝ) * η := lt_of_lt_of_le (by simpa [nsmul_eq_mul] using hn)
      (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : n ≤ m)) hη.le)
    exact ⟨m, by omega, η, hnum, hgap γ hend (m + 1) (by omega)⟩
  · have hIoo := mem_Ioo_of_not_endpoint hend
    have : ∀ x, NeZero (D₀ x + D₁ x) := fun x ↦ ⟨by have := hD₀ x; omega⟩
    let x₀ : Fin s := ⟨0, hs⟩
    let q : JointMixedPhysical d₀ d₁ D₀ D₁ := .inr (.inl ⟨x₀, ⟨0, hD₀ x₀⟩, ⟨0, hD₁ x₀⟩⟩)
    have : Nonempty (Fin (jointMixedPhysicalDim d₀ d₁ D₀ D₁)) :=
      ⟨Fintype.equivFin _ q⟩
    obtain ⟨m, hm, η, _, hnum, hgap⟩ :=
      exists_strict_window_of_parentChainInteraction_gap _ one_le_two
        (exists_hamiltonian_parentChainInteraction_toTensorFromBlocks_gap_of_wordTupleSpanTop
          (fun _ ↦ 1) (weightedJointMixedEndpointInterpolation w A₀ A₁ γ) (fun _ ↦ one_ne_zero)
          one_pos (wordTupleSpanTop_weightedJointMixedEndpointInterpolation A₀ A₁ hw h₀ h₁ hIoo)
          (by decide : 1 + 1 ≤ 2))
    refine ⟨m, hm, η, by simpa only [Nat.cast_ofNat, show ((2 : ℝ) - 1) ^ 2 = 1 by norm_num]
      using hnum, ?_⟩
    rw [weightedJointMixedEndpointParentInteraction_eq_toMatrix'_parentInteraction A₀ A₁ w hIoo]
    rwa [show m + 2 - 1 = m + 1 by omega] at hgap

private theorem eventually_weightedJointMixedEndpoint_periodic_long_gap (hw : ∀ x, 0 < w x)
    (h₀ : WordTupleSpanTop A₀ 1) (h₁ : WordTupleSpanTop A₁ 1) (hs : 0 < s)
    (hD₀ : ∀ x, 0 < D₀ x) (hD₁ : ∀ x, 0 < D₁ x) (γ₀ : unitInterval) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N₀ : ℕ, ∀ᶠ γ : unitInterval in 𝓝 γ₀,
      ∀ (N : ℕ) [NeZero N], N₀ ≤ N →
        ∀ μ : ℂ, Module.End.HasEigenvalue (Matrix.toEuclideanLin (translationInvariant N
          (weightedJointMixedEndpointParentInteraction w A₀ A₁ γ)).hamiltonian) μ →
          μ = 0 ∨ (δ : ℂ) ≤ μ := by
  obtain ⟨m, hm, η, hnum, hgap⟩ :=
    exists_strict_weightedJointMixedEndpoint_open_window A₀ A₁ hw h₀ h₁ hs hD₀ hD₁ γ₀
  have hmpos : 0 < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  obtain ⟨η', hη'lower, hη'upper⟩ :=
    exists_between ((div_lt_iff₀ hmpos).2 (by simpa only [mul_comm] using hnum))
  have hcont := continuous_weightedJointMixedEndpointParentInteraction A₀ A₁ hw h₀ h₁ hD₀ hD₁
  have hnearReal : ∀ᶠ γ : ℝ in 𝓝 (γ₀ : ℝ),
      ∀ μ : ℂ, Module.End.HasEigenvalue (Matrix.toEuclideanLin (chainTranslates 2 (m + 1)
          (weightedJointMixedEndpointParentInteraction w A₀ A₁ γ)).hamiltonian) μ →
        μ = 0 ∨ (η' : ℂ) ≤ μ :=
    ManyBody.eventually_forall_hasEigenvalue
      ((ManyBody.Interaction.continuous_hamiltonian_chainTranslates 2 (m + 1)).comp
        hcont).continuousAt
      (Filter.Eventually.of_forall fun γ ↦ posSemidef_hamiltonian_chainTranslates
        (posSemidef_weightedJointMixedEndpointParentInteraction w A₀ A₁ γ) (m + 1))
      (by simp_rw [ManyBody.groundSpace_zero]; exact
        (continuous_ker_hamiltonian_chainTranslates_blockInserted_starProjection
          (fun _ ↦ weightedJointMixedEndpointBase w A₀ A₁) (fun _ ↦ continuous_const)
          (fun γ x ↦ bondInterpolationMatrix (D₀ x) (D₁ x) γ)
          (fun x ↦ continuous_bondInterpolationMatrix (D₀ x) (D₁ x))
          (fun _ ↦ wordTupleSpanTop_weightedJointMixedEndpointBase A₀ A₁ hw h₀ h₁)
          (fun γ x ↦ bondInterpolationMatrix_ne_zero (hD₀ x) (hD₁ x) γ)
          (by omega : 2 ≤ m + 1)).continuousAt) hgap hη'upper
  have hnear := continuous_subtypeVal.continuousAt.eventually hnearReal
  have hnum' : 1 < (m : ℝ) * η' := by
    simpa only [mul_comm] using (div_lt_iff₀ hmpos).1 hη'lower
  let δK : ℝ := ((m : ℝ) * η' - 1) / ((m : ℝ) - 1)
  have hδK : 0 < δK := div_pos (sub_pos.mpr hnum')
    (by have : (2 : ℝ) ≤ m := (by exact_mod_cast hm); linarith)
  obtain ⟨δE, hδE, hEndpoint⟩ :=
    exists_uniform_weightedJointMixedEndpoint_periodic_endpoints_gap A₀ A₁ hw h₀ h₁ hD₀ hD₁
  refine ⟨min δK δE, lt_min hδK hδE, 2 * m, ?_⟩
  filter_upwards [hnear] with γ hOpen; intro N _ hN
  by_cases hend : (γ : ℝ) = 0 ∨ (γ : ℝ) = 1
  · exact ManyBody.forall_hasEigenvalue_mono (min_le_right δK δE) (hEndpoint γ hend N (by omega))
  · have hIoo := mem_Ioo_of_not_endpoint hend
    have hKnabe :=
      (hamiltonian_parentRingInteraction_gap_of_hamiltonian_parentChainInteraction_gap
        (toTensorFromBlocks (μ := fun _ ↦ 1)
          (weightedJointMixedEndpointInterpolation w A₀ A₁ γ)) (R := 2) (m := m) (by norm_num) hm
        (by simpa only [Nat.cast_ofNat, show ((2 : ℝ) - 1) ^ 2 = 1 by norm_num] using hnum')
        (by rw [show m + 2 - 1 = m + 1 by omega]
            rwa [weightedJointMixedEndpointParentInteraction_eq_toMatrix'_parentInteraction
              A₀ A₁ w hIoo] at hOpen)).2 N hN
    rw [weightedJointMixedEndpointParentInteraction_eq_toMatrix'_parentInteraction A₀ A₁ w hIoo]
    refine ManyBody.forall_hasEigenvalue_mono (min_le_left δK δE) ?_
    simpa only [δK, Nat.cast_ofNat, show ((2 : ℝ) - 1) ^ 2 = 1 by norm_num,
      show (m : ℝ) - 2 + 1 = (m : ℝ) - 1 by ring] using hKnabe

/-- **Closed-interval uniform periodic spectral gap for the physically weighted joint mixed path:**
one positive constant `δ > 0` bounds every nonzero eigenvalue of the periodic Hamiltonian of
`weightedJointMixedEndpointParentInteraction w A₀ A₁ γ` uniformly over all `γ ∈ [0, 1]` and all
ring lengths `N ≥ 2`.
Source: GLM23, arXiv:2203.12563v3, Section 5, lines 1690–1777; arXiv:1010.3732, Appendix A. -/
theorem exists_uniform_weightedJointMixedEndpointParentInteraction_gap (hw : ∀ x, 0 < w x)
    (h₀ : WordTupleSpanTop A₀ 1) (h₁ : WordTupleSpanTop A₁ 1)
    (hD₀ : ∀ x, 0 < D₀ x) (hD₁ : ∀ x, 0 < D₁ x) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ γ : unitInterval, ∀ (N : ℕ) (hN : 2 ≤ N),
      haveI : NeZero N := ⟨by omega⟩;
      ∀ μ : ℂ, Module.End.HasEigenvalue (Matrix.toEuclideanLin (translationInvariant N
        (weightedJointMixedEndpointParentInteraction w A₀ A₁ γ)).hamiltonian) μ →
        μ = 0 ∨ (δ : ℂ) ≤ μ := by
  by_cases hs : s = 0
  · subst hs
    have hbase : weightedJointMixedEndpointBase w A₀ A₁ = jointMixedEndpointBase A₀ A₁ :=
      funext fun x ↦ Fin.elim0 x
    simp only [weightedJointMixedEndpointParentInteraction, hbase]
    exact exists_uniform_jointMixedEndpointParentInteraction_gap A₀ A₁ h₀ h₁ hD₀ hD₁
  have hcompact : IsCompact (Set.univ : Set unitInterval) := isCompact_univ
  obtain ⟨δ₀, hδ₀, N₀, hlong⟩ := hcompact.exists_uniform_pos_nat_bounds
    (fun δ N₀ γ ↦ ∀ (N : ℕ) [NeZero N], N₀ ≤ N →
      ∀ μ : ℂ, Module.End.HasEigenvalue (Matrix.toEuclideanLin (translationInvariant N
        (weightedJointMixedEndpointParentInteraction w A₀ A₁ γ)).hamiltonian) μ →
        μ = 0 ∨ (δ : ℂ) ≤ μ)
    (fun hle hgap N _ hN ↦ ManyBody.forall_hasEigenvalue_mono hle (hgap N hN))
    (fun hle hgap N _ hN ↦ hgap N (hle.trans hN))
    (fun γ _ ↦ eventually_weightedJointMixedEndpoint_periodic_long_gap A₀ A₁ hw h₀ h₁ (by omega)
      hD₀ hD₁ γ)
  obtain ⟨δ, hδ, hgap⟩ := Nat.exists_pos_forall_of_eventually
    (P := fun N δ ↦ ∀ hN : 2 ≤ N, ∀ γ : unitInterval,
      haveI : NeZero N := ⟨by omega⟩;
      ∀ μ : ℂ, Module.End.HasEigenvalue (Matrix.toEuclideanLin (translationInvariant N
        (weightedJointMixedEndpointParentInteraction w A₀ A₁ γ)).hamiltonian) μ →
        μ = 0 ∨ (δ : ℂ) ≤ μ)
    (fun N η δ hle h hN γ ↦ ManyBody.forall_hasEigenvalue_mono hle (h hN γ))
    (fun N ↦ by
      by_cases hN : 2 ≤ N
      · have : NeZero N := ⟨by omega⟩
        obtain ⟨η, hη, hfixed⟩ := hcompact.exists_uniform_forall_hasEigenvalue
          (((ManyBody.Interaction.continuous_hamiltonian_translationInvariant 2 N).comp
            (continuous_weightedJointMixedEndpointParentInteraction A₀ A₁ hw h₀ h₁ hD₀ hD₁)).comp
            continuous_subtypeVal)
          (fun γ ↦ posSemidef_hamiltonian_translationInvariant
            (posSemidef_weightedJointMixedEndpointParentInteraction w A₀ A₁ γ))
          (by
            simp_rw [ManyBody.groundSpace_zero]
            exact continuous_weightedJointMixedEndpointParentInteraction_groundSpace_starProjection
              A₀ A₁ hw h₀ h₁ hD₀ hD₁ hN)
        exact ⟨η, hη, fun _ γ ↦ hfixed γ (Set.mem_univ γ)⟩
      · exact ⟨1, one_pos, fun h ↦ (hN h).elim⟩)
    hδ₀ (fun N hN _ γ ↦ by have : NeZero N := ⟨by omega⟩; exact hlong γ (Set.mem_univ γ) N hN)
  exact ⟨δ, hδ, fun γ N hN ↦ hgap N hN γ⟩

end GroundSpaceAndUniformGap

end
end MPSTensor.MPOSymmetry
