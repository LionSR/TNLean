/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Tensor.Defs
public import QICLean.Channel.KrausMap.KrausMap
import QICLean.Algebra.Matrix.MatrixAux
import QICLean.Analysis.FunctionalCalculus.MatrixSqrt
import QICLean.Channel.Irreducible.CollatzWielandt
import QICLean.Channel.Irreducible.AdjointFamily
import QICLean.Channel.Irreducible.InvariantProjection
import TNLean.MPS.CanonicalForm.NormalBlocks.NormalTensorGauge
import TNLean.MPS.Transfer.Primitivity.ImpliesStronglyIrreducible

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

/-- A positive definite solution of `P * σ * P = k • σ` is scalar. -/
private theorem eq_smul_one_of_mul_mul_eq {σ P : Matrix (Fin D) (Fin D) ℂ} (hσ : σ.PosDef)
    (hP : P.PosDef) {s : ℝ} (hs : 0 < s) (h : P * σ * P = ((s : ℂ) * s) • σ) :
    P = (s : ℂ) • 1 := by
  set Δ := P - (s : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ) with hΔ
  set Q := P + (s : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ) with hQ
  have hs' : (0 : ℂ) < (s : ℂ) := by exact_mod_cast hs
  have hQu : IsUnit Q.det := (hP.add (PosDef.one.smul hs')).isUnit.map Matrix.detMonoidHom
  have hcomm : Δ * Q = Q * Δ := by
    simp only [hΔ, hQ, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
    module
  have h1 : Δ * σ * Q = -(Q * σ * Δ) := by
    simp only [hΔ, hQ, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, h]
    module
  have hΔQ : Δ * Q⁻¹ = Q⁻¹ * Δ := by
    calc Δ * Q⁻¹ = Q⁻¹ * (Q * Δ) * Q⁻¹ := by rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hQu,
          Matrix.one_mul]
      _ = Q⁻¹ * Δ := by rw [← hcomm, Matrix.mul_assoc, Matrix.mul_assoc,
          Matrix.mul_nonsing_inv _ hQu, Matrix.mul_one]
  have h2 : (Δ * σ * Δ).trace = 0 := by
    have h3 := congrArg (fun M => (Δ * Q⁻¹ * M).trace) h1
    have h4 : (Δ * Q⁻¹ * (Δ * σ * Q)).trace = (Δ * σ * Δ).trace := by
      rw [hΔQ, trace_mul_comm, Matrix.mul_assoc, ← Matrix.mul_assoc Q, Matrix.mul_nonsing_inv _ hQu,
        Matrix.one_mul]
    have h5 : (Δ * Q⁻¹ * (Q * σ * Δ)).trace = (Δ * σ * Δ).trace := by
      rw [Matrix.mul_assoc Δ, ← Matrix.mul_assoc Q⁻¹, ← Matrix.mul_assoc Q⁻¹,
        Matrix.nonsing_inv_mul _ hQu, Matrix.one_mul, ← Matrix.mul_assoc]
    simp only [Matrix.mul_neg, trace_neg] at h3
    rw [h4, h5] at h3
    exact self_eq_neg.mp h3
  have hΔh : Δᴴ = Δ := by
    rw [hΔ, conjTranspose_sub, hP.isHermitian.eq, conjTranspose_smul, conjTranspose_one]
    simp
  have h3 : (Δ * σ * Δᴴ) = 0 := by
    rw [← (hσ.posSemidef.mul_mul_conjTranspose_same Δ).trace_eq_zero_iff, hΔh, h2]
  have h4 : Δ = 0 := by
    by_contra hne
    have h5 : Δᴴ * Δ ≠ 0 := fun h0 => hne (conjTranspose_mul_self_eq_zero.mp h0)
    refine (Matrix.PosDef.trace_mul_pos_of_posSemidef_of_ne_zero hσ
      (posSemidef_conjTranspose_mul_self Δ) h5).ne' ?_
    rw [← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc, hΔh, h2]
  exact sub_eq_zero.mp h4

/-- **The gauge between balanced tensors is unitary.** Let `A` be normal and let `C i = c X⁻¹ A i X`
with `c ≠ 0`. If both tensors are balanced, then `c` has modulus one and `X` can be replaced by a
unitary matrix. Source: arXiv:2011.12127, lines 1084–1090. -/
theorem IsBalanced.exists_unitary_gauge [NeZero D] {A C : MPTensor α (Fin D)}
    (hA : Kraus.IsNormal A) {σ τ : Matrix (Fin D) (Fin D) ℂ} (hσ : IsBalanced A σ)
    (hτ : IsBalanced C τ) {c : ℂ} {X : GL (Fin D) ℂ}
    (hC : ∀ i, C i = c • (((X⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ) * A i * X)) :
    star c * c = 1 ∧ ∃ W ∈ Matrix.unitaryGroup (Fin D) ℂ, ∀ i, C i = c • (Wᴴ * A i * W) := by
  classical
  have hXX : ((X⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ) * X = 1 := X.inv_mul
  have hXX' : (X : Matrix (Fin D) (Fin D) ℂ) * ((X⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ) =
      1 := X.mul_inv
  set x : Matrix (Fin D) (Fin D) ℂ := (X : Matrix (Fin D) (Fin D) ℂ) with hx
  set y : Matrix (Fin D) (Fin D) ℂ := ((X⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ) with hy
  have hXXh : xᴴ * yᴴ = 1 := by rw [← conjTranspose_mul, hXX, conjTranspose_one]
  have hXXh' : yᴴ * xᴴ = 1 := by rw [← conjTranspose_mul, hXX', conjTranspose_one]
  have hIrr : IsIrreducibleMap (Kraus.mapLM A) :=
    Kraus.isIrreducibleMap_mapLM_of_isIrreducibleFamily A (isIrreducibleFamily_of_isNormal A hA)
  have hIrr' := Kraus.isIrreducibleMap_mapLM_conjTranspose A hIrr
  -- the two transported fixed points
  have hpos1 : (x * τ * xᴴ).PosDef :=
    (Matrix.IsUnit.posDef_star_right_conjugate_iff X.isUnit).mpr hτ.posDef
  have hpos2 : (yᴴ * τ * y).PosDef :=
    (Matrix.IsUnit.posDef_star_left_conjugate_iff (X⁻¹).isUnit).mpr hτ.posDef
  have h1 : (star c * c) • Kraus.mapLM A (x * τ * xᴴ) = x * τ * xᴴ := by
    conv_rhs => rw [← hτ.right_fixed, mapLM_eq_sum]
    rw [mapLM_eq_sum, Finset.smul_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hC, conjTranspose_smul, conjTranspose_mul, conjTranspose_mul]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1
    symm
    calc _ = (x * y) * A i * (x * τ * xᴴ) * (A i)ᴴ * (yᴴ * xᴴ) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hXX', hXXh', Matrix.one_mul, Matrix.mul_one]
  have h2 : (star c * c) • Kraus.mapLM (fun i => (A i)ᴴ) (yᴴ * τ * y) = yᴴ * τ * y := by
    conv_rhs => rw [← hτ.left_fixed, mapLM_eq_sum]
    rw [mapLM_eq_sum, Finset.smul_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hC, conjTranspose_smul, conjTranspose_mul, conjTranspose_mul]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, conjTranspose_conjTranspose,
      conjTranspose_smul, conjTranspose_mul, star_star]
    rw [mul_comm c]
    congr 1
    symm
    calc _ = (yᴴ * xᴴ) * (A i)ᴴ * (yᴴ * τ * y) * A i * (x * y) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hXX', hXXh', Matrix.one_mul, Matrix.mul_one]
  have hdual (Z : Matrix (Fin D) (Fin D) ℂ) :
      (σ * Kraus.mapLM A Z).trace = (σ * Z).trace := by
    conv_rhs => rw [← hσ.left_fixed, mapLM_eq_sum]
    rw [mapLM_eq_sum, Finset.mul_sum, Finset.sum_mul, trace_sum, trace_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [conjTranspose_conjTranspose, ← Matrix.mul_assoc, trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have hcc : star c * c = 1 := by
    have h3 := congrArg (fun M => (σ * M).trace) h1
    simp only [Matrix.mul_smul, trace_smul, hdual, smul_eq_mul] at h3
    exact mul_right_cancel₀ (Matrix.PosDef.trace_mul_pos_of_posSemidef_of_ne_zero hσ.posDef
      hpos1.posSemidef hpos1.isUnit.ne_zero).ne' (h3.trans (one_mul _).symm)
  rw [hcc, one_smul] at h1 h2
  refine ⟨hcc, ?_⟩
  obtain ⟨a, ha⟩ := eigenvector_eq_smul_of_irreducible_positive (Kraus.mapLM A)
    (Kraus.isPositiveMap_mapLM A) hIrr zero_le_one hσ.posDef
    (by rw [hσ.right_fixed, Complex.ofReal_one, one_smul])
    (h1.trans (by rw [Complex.ofReal_one, one_smul]))
  obtain ⟨b, hb⟩ := eigenvector_eq_smul_of_irreducible_positive _
    (Kraus.isPositiveMap_mapLM fun i => (A i)ᴴ) hIrr' zero_le_one hσ.posDef
    (by rw [hσ.left_fixed, Complex.ofReal_one, one_smul])
    (h2.trans (by rw [Complex.ofReal_one, one_smul]))
  have hpos {r : ℂ} {M : Matrix (Fin D) (Fin D) ℂ} (hM : M.PosDef) (h : M = r • σ) : 0 < r := by
    have h3 := hM.trace_pos
    rw [h, trace_smul, smul_eq_mul] at h3
    exact (pos_iff_pos_of_mul_pos h3).mpr hσ.posDef.trace_pos
  have ha0 := hpos hpos1 ha
  have hb0 := hpos hpos2 hb
  obtain ⟨a, rfl⟩ : ∃ r : ℝ, (r : ℂ) = a := ⟨a.re, Complex.ext rfl (Complex.lt_def.mp ha0).2⟩
  obtain ⟨b, rfl⟩ : ∃ r : ℝ, (r : ℂ) = b := ⟨b.re, Complex.ext rfl (Complex.lt_def.mp hb0).2⟩
  have ha' : 0 < a := by exact_mod_cast ha0
  have hb' : 0 < b := by exact_mod_cast hb0
  -- hence `x xᴴ σ x xᴴ` is a multiple of `σ`
  have hτb : τ = (b : ℂ) • (xᴴ * σ * x) := by
    calc τ = (xᴴ * yᴴ) * τ * (y * x) := by rw [hXXh, hXX, Matrix.one_mul, Matrix.mul_one]
      _ = xᴴ * (yᴴ * τ * y) * x := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hb, Matrix.mul_smul, Matrix.smul_mul]
  have hs2 : 0 < a / b := div_pos ha' hb'
  have hP := eq_smul_one_of_mul_mul_eq hσ.posDef
    (hP := (Matrix.IsUnit.posDef_star_right_conjugate_iff X.isUnit).mpr PosDef.one)
    (Real.sqrt_pos.mpr hs2) (by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hs2.le, Complex.ofReal_div, div_eq_inv_mul,
        mul_smul, ← ha, hτb]
      rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul, inv_mul_cancel₀ hb0.ne', one_smul]
      simp only [star_eq_conjTranspose, Matrix.mul_one, Matrix.mul_assoc, ← hx])
  rw [Matrix.mul_one, star_eq_conjTranspose, ← hx] at hP
  set s := Real.sqrt (a / b)
  have hs : 0 < s := Real.sqrt_pos.mpr hs2
  have hss : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
  have hsc : ((Real.sqrt s : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hss.ne'
  have hsq : ((Real.sqrt s : ℝ) : ℂ) * (Real.sqrt s : ℝ) = s := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hs.le]
  have hW : ((Real.sqrt s : ℝ) : ℂ)⁻¹ • x ∈ Matrix.unitaryGroup (Fin D) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, star_smul, star_eq_conjTranspose, Matrix.smul_mul,
      Matrix.mul_smul, hP, smul_smul, smul_smul, star_inv₀, Complex.star_def, Complex.conj_ofReal,
      ← hsq]
    rw [show ((Real.sqrt s : ℝ) : ℂ)⁻¹ * ((Real.sqrt s : ℝ) : ℂ)⁻¹ *
      (((Real.sqrt s : ℝ) : ℂ) * (Real.sqrt s : ℝ)) = 1 by field_simp, one_smul]
  refine ⟨_, hW, fun i => ?_⟩
  have hinv : (((Real.sqrt s : ℝ) : ℂ)⁻¹ • x)ᴴ = ((Real.sqrt s : ℝ) : ℂ) • y := by
    have h3 := (Matrix.mem_unitaryGroup_iff').mp hW
    rw [star_eq_conjTranspose] at h3
    calc _ = (((Real.sqrt s : ℝ) : ℂ)⁻¹ • x)ᴴ * ((((Real.sqrt s : ℝ) : ℂ)⁻¹ • x) *
          (((Real.sqrt s : ℝ) : ℂ) • y)) := by
          rw [smul_mul_smul_comm, inv_mul_cancel₀ hsc, one_smul, hXX', Matrix.mul_one]
      _ = _ := by rw [← Matrix.mul_assoc, h3, Matrix.one_mul]
  rw [hinv, hC i, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul,
    mul_assoc c, mul_inv_cancel₀ hsc, mul_one]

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
