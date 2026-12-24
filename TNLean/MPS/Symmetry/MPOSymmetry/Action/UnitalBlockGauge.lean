/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Analysis.FunctionalCalculus.MatrixSqrt
public import TNLean.MPS.CanonicalForm.BlockSeparation.SimultaneousBlocking
public import TNLean.MPS.Symmetry.GappedPath.ExactMPSPhaseGaugeInvariance
public import TNLean.MPS.Symmetry.MPOSymmetry.Action.TransferMetric
import TNLean.MPS.CanonicalForm.BlockSeparation.DirectSum
import TNLean.MPS.Tensor.Words.ScaledNormality

/-!
# Unital representatives of a family of blocks with a symmetry

Conjugating every block by the square root of its transfer eigenvector and dividing by the square
root of the eigenvalue gives unital blocks with the same rays of periodic states. If the symmetry
operators and their physical adjoints act exactly, blocks joined by a transition have the same
eigenvalue, so the operators act exactly on the unital blocks with the same multiplicities.

Source context: Garre-Rubio, Lootens and Molnár, arXiv:2203.12563v3, equation `fusiontensors2` and
Section 5, lines 1240–1331.
-/

@[expose] public section

open MPTensor

open scoped Matrix BigOperators ComplexOrder MatrixOrder

namespace MPSTensor.MPOSymmetry

variable {ι : Type*} {d s : ℕ} {χ : ι → ℕ} {D : Fin s → ℕ}
  {M : ι → Fin s → Fin s → ℕ} {T : ∀ a, MPOTensor d (χ a)}
  {A : ∀ x : Fin s, MPSTensor d (D x)}

/-- **Unital blocks with the same action.** Source context: arXiv:2203.12563, `fusiontensors2`. -/
theorem exists_unital_isBiorthogonalDecomposition
    (hspan : WordTupleSpanTop A 1) (hD : ∀ x, 0 < D x)
    {V : ∀ a x y, Fin (M a x y) → Matrix (Fin (D y)) (Fin (χ a * D x)) ℂ}
    {W : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ a * D x)) (Fin (D y)) ℂ}
    {V' : ∀ a x y, Fin (M a y x) → Matrix (Fin (D y)) (Fin (χ a * D x)) ℂ}
    {W' : ∀ a x y, Fin (M a y x) → Matrix (Fin (χ a * D x)) (Fin (D y)) ℂ}
    (hA : ∀ a x, IsBiorthogonalDecomposition (MPOTensor.actTensor (T a) (A x))
      (fun q : (y : Fin s) × Fin (M a x y) ↦ A q.1)
      (fun q ↦ V a x q.1 q.2) (fun q ↦ W a x q.1 q.2))
    (hA' : ∀ a x, IsBiorthogonalDecomposition
      (MPOTensor.actTensor (MPOTensor.physicalAdjointTensor (T a)) (A x))
      (fun q : (y : Fin s) × Fin (M a y x) ↦ A q.1)
      (fun q ↦ V' a x q.1 q.2) (fun q ↦ W' a x q.1 q.2)) :
    ∃ (B : ∀ x : Fin s, MPSTensor d (D x))
      (VB : ∀ a x y, Fin (M a x y) → Matrix (Fin (D y)) (Fin (χ a * D x)) ℂ)
      (WB : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ a * D x)) (Fin (D y)) ℂ),
      (∀ x, Kraus.IsNormal (B x)) ∧ (∀ x, Kraus.IsUnital (B x)) ∧ BlocksNotGaugePhaseEquiv B ∧
      (∀ x, SamePositiveMpvRay (A x) (B x)) ∧
      ∀ a x, IsBiorthogonalDecomposition (MPOTensor.actTensor (T a) (B x))
        (fun q : (y : Fin s) × Fin (M a x y) ↦ B q.1)
        (fun q ↦ VB a x q.1 q.2) (fun q ↦ WB a x q.1 q.2) := by
  obtain ⟨r, ρ, Λ, h⟩ := exists_transferMetric hspan hD
  have hr {a : ι} {x y : Fin s} (μ : Fin (M a x y)) : r x = r y :=
    h.radius_eq (M' := fun a x y ↦ M a y x) hD hA hA' (fun _ _ ↦ Iff.rfl) μ.pos
  let Y x : Matrix (Fin (D x)) (Fin (D x)) ℂ := CFC.sqrt (ρ x)
  have hY x : (Y x)ᴴ = Y x := Matrix.conjTranspose_cfc_sqrt _
  have hYY x : Y x * Y x = ρ x := CFC.sqrt_mul_sqrt_self _ (h.right_posDef x).posSemidef.nonneg
  have hinv x : (Y x)⁻¹ * Y x = 1 :=
    Matrix.nonsing_inv_mul _ (h.right_posDef x).isUnit_det_cfc_sqrt
  have hinv' x : Y x * (Y x)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (h.right_posDef x).isUnit_det_cfc_sqrt
  let c x : ℂ := ((√(r x))⁻¹ : ℝ)
  have hc x : c x ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_pos.mpr (h.radius_pos x)).ne')
  let G x : GL (Fin (D x)) ℂ := ⟨(Y x)⁻¹, Y x, hinv x, hinv' x⟩
  let B x : MPSTensor d (D x) := fun i ↦ c x • ((Y x)⁻¹ * A x i * Y x)
  have hgauge x : GaugeEquiv (c x • A x) (B x) :=
    ⟨G x, fun i ↦ by simp [B, G]⟩
  have hnormal x : Kraus.IsNormal (A x) := (hspan.isInjective_one x).isNormal
  refine ⟨B, fun a ↦ ofAnalysisSlice fun x y μ β ↦ (Y y)⁻¹ * analysisSlice (V a) x y μ β * Y x,
    fun a ↦ ofSynthesisSlice fun x y μ β ↦ (Y x)⁻¹ * synthesisSlice (W a) x y μ β * Y y,
    fun x ↦ isNormal_of_gaugeEquiv ((isNormal_smul_iff (hc x) (A x)).mpr (hnormal x)) (hgauge x),
    fun x ↦ ?_, (hspan.blocksNotGaugePhaseEquiv hD).of_gaugePhaseEquiv fun x ↦
      ⟨G x, c x, hc x, fun i ↦ rfl⟩,
    fun x ↦ samePositiveMpvRay_of_smul_gaugeEquiv _ (hc x) (hgauge x), fun a ↦ ?_⟩
  · have hcc : c x * star (c x) * (r x : ℂ) = 1 := by
      simp only [c, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
      rw [← mul_inv, Real.mul_self_sqrt (h.radius_pos x).le, inv_mul_cancel₀ (h.radius_pos x).ne',
        Complex.ofReal_one]
    have hright : ∑ i, A x i * ρ x * (A x i)ᴴ = (r x : ℂ) • ρ x := h.right x
    calc ∑ i, B x i * (B x i)ᴴ
        = (c x * star (c x)) • ((Y x)⁻¹ * (∑ i, A x i * ρ x * (A x i)ᴴ) * (Y x)⁻¹) := by
          simp only [B, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hY,
            Matrix.conjTranspose_nonsing_inv, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
            Matrix.mul_sum, Matrix.sum_mul, Finset.smul_sum, ← hYY, Matrix.mul_assoc]
          simp only [mul_comm]
      _ = 1 := by
          rw [hright, Matrix.mul_smul, Matrix.smul_mul, smul_smul, hcc, one_smul, ← hYY,
            ← Matrix.mul_assoc, hinv, Matrix.one_mul, hinv']
  · refine (forall_isBiorthogonalDecomposition_actTensor_iff _ _ _ _).mpr ?_
    rw [synthesisSlice_ofSynthesisSlice, analysisSlice_ofAnalysisSlice]
    have hS := (forall_isBiorthogonalDecomposition_actTensor_iff _ _ _ _).mp (hA a)
    have hmid {x y z : Fin s} (P : Matrix (Fin (D y)) (Fin (D x)) ℂ)
        (Q : Matrix (Fin (D x)) (Fin (D z)) ℂ) :
        (Y y)⁻¹ * P * Y x * ((Y x)⁻¹ * Q * Y z) = (Y y)⁻¹ * (P * Q) * Y z := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (Y x) (Y x)⁻¹, hinv', Matrix.one_mul]
    refine ⟨fun x β α i ↦ ?_, fun x y μ ν ↦ ?_, fun x y z hyz μ ν ↦ ?_⟩
    · calc ∑ j, MPOTensor.physicalSlice (T a) β α i j • B x j
          = c x • ((Y x)⁻¹ * (∑ j, MPOTensor.physicalSlice (T a) β α i j • A x j) * Y x) := by
            simp only [B, Matrix.mul_sum, Matrix.sum_mul, Finset.smul_sum, Matrix.mul_smul,
              Matrix.smul_mul]
            exact Finset.sum_congr rfl fun _ _ ↦ smul_comm _ _ _
        _ = _ := by
            rw [hS.act]
            simp only [Matrix.mul_sum, Matrix.sum_mul, Finset.smul_sum]
            refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun μ _ ↦ ?_
            have hcy : c x = c y := by simp only [c, hr μ]
            simp only [B, Matrix.mul_smul, Matrix.smul_mul, hmid, hcy]
    · simp only [hmid, ← Matrix.sum_mul, ← Matrix.mul_sum, hS.same]
      split_ifs <;> simp [hinv]
    · simp only [hmid, ← Matrix.sum_mul, ← Matrix.mul_sum, hS.ne x y z hyz, Matrix.mul_zero,
        Matrix.zero_mul]

end MPSTensor.MPOSymmetry
