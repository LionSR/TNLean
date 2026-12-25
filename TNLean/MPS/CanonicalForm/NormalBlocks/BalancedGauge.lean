/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Tensor.Defs
public import QICLean.Channel.KrausMap.KrausMap
import QICLean.Channel.Irreducible.AdjointFamily
import TNLean.MPS.CanonicalForm.NormalBlocks.NormalTensorGauge
import TNLean.MPS.Transfer.Irreducible.UnitaryGauge
import TNLean.MPS.Transfer.Primitivity.ImpliesStronglyIrreducible
import QICLean.Algebra.Matrix.MatrixKernelRigidity

/-!
# The balanced gauge of a normal tensor

A normal tensor has a multiple and a gauge in which one positive definite matrix is fixed both by
the transfer map and by its adjoint. In this gauge every gauge transformation between two tensors
of the same state is a multiple of a unitary, also when complex conjugation or transposition is
applied to the matrices of the tensor. In the left-canonical gauge this fails for transposition,
because the transposed tensor is right-canonical.

Source: arXiv:2011.12127, Section III.A, `Papers/2011.12127/TN-Review-main.tex`, lines 1084–1090
and 1116–1120, where the gauges of time reversal and reflection are taken to be unitary.
-/

public section

open Matrix
open scoped ComplexOrder MatrixOrder

namespace MPSTensor

variable {α : Type*} [Fintype α] {D : ℕ}

/-- **Balanced tensor.** The positive definite matrix `σ` is a fixed point of the transfer map
`X ↦ ∑ i, A i * X * (A i)ᴴ` and of its adjoint `X ↦ ∑ i, (A i)ᴴ * X * A i`.
Used for arXiv:2011.12127, lines 1116–1120. -/
structure IsBalanced (A : MPTensor α (Fin D)) (σ : Matrix (Fin D) (Fin D) ℂ) : Prop where
  /-- The common fixed point is positive definite. -/
  posDef : σ.PosDef
  /-- It is fixed by the transfer map. -/
  right_fixed : Kraus.mapLM A σ = σ
  /-- It is fixed by the adjoint of the transfer map. -/
  left_fixed : Kraus.mapLM (fun i => (A i)ᴴ) σ = σ

private theorem mapLM_eq_sum (K : α → Matrix (Fin D) (Fin D) ℂ) (Z : Matrix (Fin D) (Fin D) ℂ) :
    Kraus.mapLM K Z = ∑ i, K i * Z * (K i)ᴴ := rfl

private theorem posDef_cfc_sqrt {σ : Matrix (Fin D) (Fin D) ℂ} (hσ : σ.PosDef) :
    (CFC.sqrt σ).PosDef :=
  (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg σ)).posDef_iff_isUnit.mpr
    ((isUnit_iff_isUnit_det _).mpr hσ.isUnit_det_cfc_sqrt)

/-- A positive definite solution of `P * σ * P = k • σ` with `0 < k` is scalar: both
`√σ * P * √σ` and `√k • σ` are the positive square root of `k • σ ^ 2`. -/
private theorem eq_smul_one_of_mul_mul_eq {σ P : Matrix (Fin D) (Fin D) ℂ} (hσ : σ.PosDef)
    (hP : P.PosDef) {k : ℝ} (hk : 0 < k) (h : P * σ * P = (k : ℂ) • σ) :
    P = ((√k : ℝ) : ℂ) • 1 := by
  have hYh := (posDef_cfc_sqrt hσ).isHermitian.eq
  have hYY := CFC.sqrt_mul_sqrt_self σ hσ.posSemidef.nonneg
  have hk' : (0 : ℂ) ≤ ((√k : ℝ) : ℂ) := by exact_mod_cast Real.sqrt_nonneg k
  refine Matrix.ungauge_scalar_of_conjugated_scalar (CFC.sqrt σ) P _ hσ.isUnit_det_cfc_sqrt ?_
  rw [hYh, hYY]
  refine (CFC.sqrt_unique (a := (k : ℂ) • (σ * σ)) ?_ ?_).symm.trans (CFC.sqrt_unique ?_ ?_)
  · calc _ = CFC.sqrt σ * (P * (CFC.sqrt σ * CFC.sqrt σ) * P) * CFC.sqrt σ := by
          simp only [Matrix.mul_assoc]
      _ = (k : ℂ) • (CFC.sqrt σ * (CFC.sqrt σ * CFC.sqrt σ) * CFC.sqrt σ) := by
          rw [hYY, h, Matrix.mul_smul, Matrix.smul_mul]
      _ = (k : ℂ) • (CFC.sqrt σ * CFC.sqrt σ * (CFC.sqrt σ * CFC.sqrt σ)) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hYY]
  · have := hP.posSemidef.mul_mul_conjTranspose_same (CFC.sqrt σ)
    rw [hYh] at this
    exact this.nonneg
  · rw [smul_mul_smul_comm, ← Complex.ofReal_mul, Real.mul_self_sqrt hk.le]
  · exact (hσ.posSemidef.smul hk').nonneg

/-- **The gauge between balanced tensors is unitary.** Let `A` be normal and let `C i = c X⁻¹ A i X`
with `c ≠ 0`. If both tensors are balanced, then `c` has modulus one and `X` can be replaced by a
unitary matrix. Source: arXiv:2011.12127, lines 1084–1090.

The matrices `X τ X†` and `X⁻† τ X⁻¹` are positive eigenvectors of the transfer map of `A` and of
its adjoint, hence positive multiples of `σ`. So `X X† σ X X†` is a multiple of `σ` and `X X†` is
scalar. -/
theorem IsBalanced.exists_unitary_gauge [NeZero D] {A C : MPTensor α (Fin D)}
    (hA : Kraus.IsNormal A) {σ τ : Matrix (Fin D) (Fin D) ℂ} (hσ : IsBalanced A σ)
    (hτ : IsBalanced C τ) {c : ℂ} {X : GL (Fin D) ℂ}
    (hC : ∀ i, C i = c • (((X⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ) * A i * X)) :
    star c * c = 1 ∧ ∃ W ∈ Matrix.unitaryGroup (Fin D) ℂ, ∀ i, C i = c • (Wᴴ * A i * W) := by
  classical
  set x : Matrix (Fin D) (Fin D) ℂ := (X : Matrix (Fin D) (Fin D) ℂ) with hx
  set y : Matrix (Fin D) (Fin D) ℂ := ((X⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ) with hy
  have hxy : x * y = 1 := X.mul_inv
  have hyx : y * x = 1 := X.inv_mul
  have hc : c ≠ 0 := by
    rintro rfl
    refine hτ.posDef.isUnit.ne_zero ?_
    rw [← hτ.right_fixed, mapLM_eq_sum]
    simp [hC]
  have hIrr : IsIrreducibleMap (Kraus.mapLM A) :=
    Kraus.isIrreducibleMap_mapLM_of_isIrreducibleFamily A (isIrreducibleFamily_of_isNormal A hA)
  have hAx i : A i * x = c⁻¹ • (x * C i) := by
    rw [hC, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hc, one_smul, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, hxy, Matrix.one_mul]
  have hAy i : (A i)ᴴ * yᴴ = star c⁻¹ • (yᴴ * (C i)ᴴ) := by
    rw [← conjTranspose_mul, ← conjTranspose_mul, ← conjTranspose_smul, hC, Matrix.smul_mul,
      smul_smul, inv_mul_cancel₀ hc, one_smul, Matrix.mul_assoc, hxy, Matrix.mul_one]
  have h1 := mapLM_mul_mul_conjTranspose_eq_smul (a := 1) hAx (by simpa using hτ.right_fixed)
  have h2 := mapLM_mul_mul_conjTranspose_eq_smul (a := 1) hAy (by simpa using hτ.left_fixed)
  have hpos {z : ℂ} (hz : z ≠ 0) : 0 < Complex.normSq z * 1 := by simpa using hz
  obtain ⟨hcc, a, ha, hax⟩ := eq_and_exists_pos_smul_of_posDef_eigenvectors
    (Kraus.isPositiveMap_mapLM A) hIrr one_pos (hpos (inv_ne_zero hc)) hσ.posDef
    ((Matrix.IsUnit.posDef_star_right_conjugate_iff X.isUnit).mpr hτ.posDef)
    (by simpa using hσ.right_fixed) h1
  obtain ⟨-, b, hb, hbx⟩ := eq_and_exists_pos_smul_of_posDef_eigenvectors
    (Kraus.isPositiveMap_mapLM _) (Kraus.isIrreducibleMap_mapLM_conjTranspose A hIrr) one_pos
    (hpos (star_ne_zero.2 (inv_ne_zero hc))) hσ.posDef
    ((Matrix.IsUnit.posDef_star_right_conjugate_iff
      ((Matrix.isUnit_conjTranspose _).2 (X⁻¹).isUnit)).mpr hτ.posDef)
    (by simpa using hσ.left_fixed) h2
  change x * τ * xᴴ = _ at hax
  change yᴴ * τ * yᴴᴴ = _ at hbx
  rw [conjTranspose_conjTranspose] at hbx
  refine ⟨Complex.normSq_eq_conj_mul_self.symm.trans
    (by exact_mod_cast (by simpa using hcc : Complex.normSq c = 1)), ?_⟩
  -- `τ` is a multiple of `x† σ x`, so `x x† σ x x†` is a multiple of `σ`
  have hτσ : τ = (b : ℂ) • (xᴴ * σ * x) := by
    calc τ = (y * x)ᴴ * τ * (y * x) := by simp [hyx]
      _ = xᴴ * (yᴴ * τ * y) * x := by simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = _ := by rw [hbx, Matrix.mul_smul, Matrix.smul_mul]
  have hP := eq_smul_one_of_mul_mul_eq hσ.posDef (P := x * xᴴ) (k := b⁻¹ * a)
    (Matrix.PosDef.mul_conjTranspose_self _ (Matrix.vecMul_injective_of_isUnit X.isUnit))
    (by positivity) (by
      have hb' : (b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
      rw [Complex.ofReal_mul, mul_smul, ← hax, hτσ, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
        Complex.ofReal_inv, inv_mul_cancel₀ hb', one_smul]
      simp only [Matrix.mul_assoc])
  obtain ⟨W, r, hr, hxW, hyW⟩ :=
    exists_eq_smul_unitary_of_mul_conjTranspose_eq_smul_one X (by positivity) hP
  refine ⟨W, W.property, fun i ↦ ?_⟩
  rw [hC, hx, hy, hxW, hyW]
  simp [smul_smul, hr]

/-- **Existence of the balanced gauge.** Every normal tensor of positive bond dimension has a
nonzero multiple that is gauge equivalent to a balanced tensor.
Source: arXiv:2011.12127, lines 1084–1090 (canonical form). -/
theorem exists_isBalanced_gauge_of_isNormal [NeZero D] {A : MPTensor α (Fin D)}
    (hA : Kraus.IsNormal A) :
    ∃ (B : MPTensor α (Fin D)) (ζ : ℂ) (σ : Matrix (Fin D) (Fin D) ℂ),
      ζ ≠ 0 ∧ MPTensor.GaugeEquiv (ζ • A) B ∧ IsBalanced B σ := by
  classical
  obtain ⟨B, ζ, ρ, hζ, ⟨Z, hZ⟩, -, hP, hρ, -⟩ :=
    exists_hasComplementaryFixedPointGap_gauge_of_isNormal hA
  have hσ : (CFC.sqrt ρ).PosDef := posDef_cfc_sqrt hρ
  set σ := CFC.sqrt ρ
  have hσσ : σ * σ = ρ := CFC.sqrt_mul_sqrt_self ρ hρ.posSemidef.nonneg
  have hY : (CFC.sqrt σ).PosDef := posDef_cfc_sqrt hσ
  set Y := CFC.sqrt σ
  have hYY : Y * Y = σ := CFC.sqrt_mul_sqrt_self σ hσ.posSemidef.nonneg
  have hYh : Yᴴ = Y := hY.isHermitian.eq
  obtain ⟨V, hV⟩ := hY.isUnit
  set v : Matrix (Fin D) (Fin D) ℂ := ((V⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ) with hv
  have hvY : v * Y = 1 := by rw [← hV]; exact V.inv_mul
  have hYv : Y * v = 1 := by rw [← hV]; exact V.mul_inv
  have hvh : vᴴ = v := by
    calc vᴴ = vᴴ * (Y * v) := by rw [hYv, Matrix.mul_one]
      _ = (Y * v)ᴴ * v := by rw [conjTranspose_mul, hYh, Matrix.mul_assoc]
      _ = v := by rw [hYv, conjTranspose_one, Matrix.one_mul]
  refine ⟨fun i => v * B i * Y, ζ, σ, hζ, ⟨V⁻¹ * Z, fun i => ?_⟩, hσ, ?_, ?_⟩
  · beta_reduce
    rw [hZ, _root_.mul_inv_rev, inv_inv, Units.val_mul, Units.val_mul, ← hv, hV]
    simp only [Matrix.mul_assoc]
  · have hfix := hP.fixedPoint_is_fixed
    rw [mapLM_eq_sum] at hfix ⊢
    calc _ = v * (∑ i, B i * ρ * (B i)ᴴ) * v := by
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [conjTranspose_mul, conjTranspose_mul, hYh, hvh, ← hσσ, ← hYY]
          simp only [Matrix.mul_assoc]
      _ = (v * Y) * (Y * Y) * (Y * v) := by
          rw [hfix, ← hσσ, ← hYY]; simp only [Matrix.mul_assoc]
      _ = σ := by rw [hvY, hYv, hYY, Matrix.one_mul, Matrix.mul_one]
  · rw [mapLM_eq_sum]
    calc _ = Y * (∑ i, (B i)ᴴ * ((v * Y) * (Y * v)) * B i) * Y := by
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [conjTranspose_conjTranspose, conjTranspose_mul, conjTranspose_mul, hYh, hvh, ← hYY]
          simp only [Matrix.mul_assoc]
      _ = σ := by
          rw [hvY, hYv]
          simp only [Matrix.mul_one]
          rw [hP.norm, Matrix.mul_one, hYY]

end MPSTensor
