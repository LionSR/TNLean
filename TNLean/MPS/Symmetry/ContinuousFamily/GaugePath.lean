/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Tensor.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.UnitInterval
import QICLean.Algebra.Matrix.MatrixAux
import QICLean.Analysis.Topology.MatrixConjugatorPath
import QICLean.Kraus.Blocking
import TNLean.MPS.ParentHamiltonian.BoundaryMap.GroundSpaceMapContinuity
import TNLean.MPS.Tensor.Gauge.GaugeUniqueness
import TNLean.MPS.Tensor.Physical.BlockedPolar
import TNLean.MPS.Transfer.Primitivity.Growth.Blocking

/-!
# Continuous gauges along a path of normal tensors

Let `A_t` and `B_t` be continuous paths of tensors of fixed bond dimension, `A_t` normal, such that
for every `t` some gauge and some nonzero factor map `A_t` to `B_t`. Then the factor is a continuous
function of `t` and the gauge can be chosen continuous.

The words of `A_t` of a fixed length span the matrices, and the coefficients of a matrix in these
words can be chosen continuous in `t`. Hence conjugation by the gauge is continuous in `t`, and a
continuous path of conjugations is conjugation by a continuous path of matrices.
-/

public section

open MPTensor
open scoped Matrix ComplexOrder

namespace MPSTensor

/-- The coefficients of a matrix in the letters of an injective tensor can be chosen to depend
continuously on the tensor along a path. -/
theorem exists_continuous_coefficients {α : Type*} [Fintype α] {D : ℕ}
    {A : unitInterval → MPTensor α (Fin D)} (hA : Continuous A)
    (hInj : ∀ t, Kraus.IsInjective (A t)) :
    ∃ c : Matrix (Fin D) (Fin D) ℂ → α → unitInterval → ℂ,
      (∀ M i, Continuous (c M i)) ∧ ∀ t M, ∑ i, c M i t • A t i = M := by
  classical
  let P (t : unitInterval) := physicalMatrix (A t)
  let C (t : unitInterval) := ((P t)ᴴ * P t)⁻¹ * (P t)ᴴ
  have hP : Continuous P := continuous_pi fun i ↦ continuous_pi fun p ↦
    ((continuous_apply i).comp hA).matrix_elem p.1 p.2
  have hdet (t : unitInterval) : ((P t)ᴴ * P t).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.PosDef.conjTranspose_mul_self (P t)
      (injective_physicalMatrix_mulVec_of_isInjective (hInj t))).isUnit).ne_zero
  have hC : Continuous C := by
    have hG : Continuous fun t ↦ (P t)ᴴ * P t := hP.matrix_conjTranspose.matrix_mul hP
    refine Continuous.matrix_mul ?_ hP.matrix_conjTranspose
    simp only [Matrix.inv_def, Ring.inverse_eq_inv']
    exact (hG.matrix_det.inv₀ hdet).smul hG.matrix_adjugate
  refine ⟨fun M i t => ∑ p, M p.1 p.2 * C t p i, fun M i => continuous_finsetSum _ fun p _ ↦
    continuous_const.mul (hC.matrix_elem p i), fun t M => ?_⟩
  have hCP : C t * P t = 1 := by
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (hdet t).isUnit]
  ext a b
  have h := fun q ↦ congrFun (congrFun hCP q) (a, b)
  simp only [Matrix.mul_apply] at h
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [mul_assoc, ← Finset.mul_sum]
  refine (Finset.sum_congr rfl fun q _ ↦ congrArg _ (h q)).trans ?_
  simp [Matrix.one_apply]

/-- **Continuous gauges along a path of normal tensors.** Let `A_t`, `t ∈ [0,1]`, be a continuous
path of normal tensors of fixed positive bond dimension and `B_t` a continuous path of tensors, and
suppose that for every `t` there are a nonzero scalar and an invertible matrix `V` with
`B_t^i = φ V⁻¹ A_t^i V`. Then `φ` and `V` can be chosen continuous in `t`. -/
theorem exists_continuous_gauge_path {α : Type*} [Finite α] {D : ℕ} [NeZero D]
    {A B : unitInterval → MPTensor α (Fin D)} (hA : Continuous A) (hB : Continuous B)
    (hN : ∀ t, Kraus.IsNormal (A t))
    (h : ∀ t, ∃ (φ : ℂˣ) (V : GL (Fin D) ℂ), ∀ i, B t i = (φ : ℂ) • (V⁻¹.val * A t i * V.val)) :
    ∃ (φ : unitInterval → ℂˣ) (V : unitInterval → GL (Fin D) ℂ), Continuous φ ∧ Continuous V ∧
      ∀ t i, B t i = (φ t : ℂ) • ((V t)⁻¹.val * A t i * (V t).val) := by
  classical
  have : Fintype α := Fintype.ofFinite α
  choose φ Y hY using h
  have hD := NeZero.pos D
  let L := wordSpanBound D
  have hw (K : unitInterval → MPTensor α (Fin D)) (hK : Continuous K) :
      Continuous fun t => Kraus.block (K t) L :=
    continuous_pi fun w => continuous_evalWord_family K hK (List.ofFn w)
  obtain ⟨c, hc, hcA⟩ := exists_continuous_coefficients (hw A hA)
    (fun t => isInjective_block_of_wordSpanBound_le (A t) (hN t) le_rfl)
  let β (M : Matrix (Fin D) (Fin D) ℂ) (t : unitInterval) := ∑ w, c M w t • Kraus.block (B t) L w
  have hβc (M) : Continuous (β M) := continuous_finsetSum _ fun w _ =>
    (hc M w).smul ((continuous_apply w).comp (hw B hB))
  have hβ (M t) : β M t = (φ t : ℂ) ^ L • ((Y t)⁻¹.val * M * (Y t).val) := by
    have h1 (w : Fin L → α) : Kraus.block (B t) L w =
        (φ t : ℂ) ^ L • ((Y t)⁻¹.val * Kraus.block (A t) L w * (Y t).val) := by
      have := evalWord_gaugePhase (Y t)⁻¹ (φ t : ℂ) (by simpa using hY t) (List.ofFn w)
      rwa [List.length_ofFn, inv_inv] at this
    conv_rhs => rw [← hcA t M]
    simp only [β, h1, Matrix.mul_sum, Matrix.sum_mul, Finset.smul_sum, Matrix.mul_smul,
      Matrix.smul_mul, smul_smul]
    exact Finset.sum_congr rfl fun w _ => by rw [mul_comm]
  have hβ1 (t) : β 1 t 0 0 = (φ t : ℂ) ^ L := by
    rw [hβ]; simp
  have hne (t) : β 1 t 0 0 ≠ 0 := by rw [hβ1]; exact pow_ne_zero _ (φ t).ne_zero
  obtain ⟨X, hXc, hXd, hX⟩ := Matrix.exists_continuous_conjugator_path hD
    (fun t M => (β 1 t 0 0)⁻¹ • β M t)
    (fun M => (((hβc 1).matrix_elem 0 0).inv₀ hne).smul (hβc M))
    (fun t => ⟨(Y t)⁻¹, fun M => by
      rw [hβ1, hβ, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ (φ t).ne_zero), one_smul, inv_inv]⟩)
  let V (t) : GL (Fin D) ℂ := (Matrix.GeneralLinearGroup.mkOfDetNeZero (X t) (hXd t))⁻¹
  have hVi (t) : (V t)⁻¹.val = X t := by simp [V]
  have hVv (t) : (V t).val = (X t)⁻¹ := by simp [V]
  have hXic : Continuous fun t => (X t)⁻¹ := by
    simp only [Matrix.inv_def, Ring.inverse_eq_inv']
    exact (hXc.matrix_det.inv₀ hXd).smul hXc.matrix_adjugate
  have hB' (t i) : B t i = (φ t : ℂ) • ((V t)⁻¹.val * A t i * (V t).val) := by
    have h1 := hX t (A t i)
    rw [hβ1, hβ, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ (φ t).ne_zero), one_smul] at h1
    rw [hY, hVi, ← h1, hVv, Matrix.mul_assoc _ (X t),
      Matrix.mul_nonsing_inv _ (hXd t).isUnit, Matrix.mul_one]
  let N (t) := (∑ i, A t i * (A t i)ᴴ).trace
  have hN0 (t) : N t ≠ 0 := by
    intro h0
    obtain ⟨i, hi⟩ := exists_apply_ne_zero_of_isNormal (hN t)
    exact hi (Matrix.eq_zero_of_sum_mul_conjTranspose_eq_zero (A t)
      ((Matrix.posSemidef_sum Finset.univ fun i _ =>
        Matrix.posSemidef_self_mul_conjTranspose (A t i)).trace_eq_zero_iff.mp h0) i)
  have hφ (t) : (φ t : ℂ) = (∑ i, (V t).val * B t i * (V t)⁻¹.val * (A t i)ᴴ).trace * (N t)⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq₀ (hN0 t), ← smul_eq_mul, ← Matrix.trace_smul, Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : (V t).val * B t i * (V t)⁻¹.val = (φ t : ℂ) • A t i := by
      rw [hB', Matrix.mul_smul, Matrix.smul_mul]
      simp [Matrix.mul_assoc]
    rw [h1, Matrix.smul_mul]
  have hVc : Continuous fun t => (V t).val := hXic.congr fun t => (hVv t).symm
  have hVc' : Continuous fun t => (V t)⁻¹.val := hXc.congr fun t => (hVi t).symm
  have hAi (i) : Continuous fun t => A t i := (continuous_apply i).comp hA
  have hφc : Continuous fun t => (φ t : ℂ) := by
    simp only [hφ]
    refine Continuous.mul (Continuous.matrix_trace (continuous_finsetSum _ fun i _ =>
      ((hVc.matrix_mul ((continuous_apply i).comp hB)).matrix_mul hVc').matrix_mul
        (hAi i).matrix_conjTranspose)) (Continuous.inv₀ (Continuous.matrix_trace
          (continuous_finsetSum _ fun i _ => (hAi i).matrix_mul (hAi i).matrix_conjTranspose)) hN0)
  exact ⟨φ, V, Units.continuous_iff.mpr ⟨hφc, (hφc.inv₀ fun t => (φ t).ne_zero).congr
      fun t => by simp⟩,
    Units.continuous_iff.mpr ⟨hVc, hVc'⟩,
    hB'⟩

end MPSTensor
