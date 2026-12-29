/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Analysis.TraceInequality.WeightedSesquilinear
import QICLean.Analysis.Projection.MatrixStarProjection
import QICLean.Algebra.Matrix.MatrixAux

/-!
# Testing a state against an approximate projector

Project estimate for Hastings, arXiv:0705.2024v4, eq. `xbd`, lines 440–483.
Write the boundary operator as the sum of the target projection, the
factorization error and its restriction to the discarded space. Estimating
the weighted square norm of this sum keeps the errors quadratic.
-/

@[expose] public section

open scoped ComplexOrder Matrix Matrix.Norms.L2Operator

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {σ : Matrix ι ι ℂ}

omit [DecidableEq ι] in
/-- A three-term square bound in the seminorm of a positive weight.
The difference is the sum of the three squared pairwise distances. -/
theorem PosSemidef.re_trace_sq_add_three_le (hσ : σ.PosSemidef)
    (X Y Z : Matrix ι ι ℂ) :
    (σ * ((X + Y + Z)ᴴ * (X + Y + Z))).trace.re ≤
      3 * ((σ * (Xᴴ * X)).trace.re + (σ * (Yᴴ * Y)).trace.re + (σ * (Zᴴ * Z)).trace.re) := by
  have hp (A : Matrix ι ι ℂ) : 0 ≤ (σ * (Aᴴ * A)).trace.re :=
    (Complex.nonneg_iff.mp (hσ.trace_mul_nonneg (posSemidef_conjTranspose_mul_self A))).1
  have h₁ := hp (X - Y)
  have h₂ := hp (X - Z)
  have h₃ := hp (Y - Z)
  simp only [conjTranspose_add, conjTranspose_sub, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_sub, Matrix.sub_mul, trace_add, trace_sub, Complex.add_re,
    Complex.sub_re] at h₁ h₂ h₃ ⊢
  linarith only [h₁, h₂, h₃]

/-- A boundary contraction `B` followed on its right by a projection `Z`
approximates a projection `P`. Its effect has small probability in every
state with small `P` probability and small leakage outside `Z`.
Only the square of the operator-norm error occurs. -/
theorem PosSemidef.re_trace_boundary_effect_le (hσ : σ.PosSemidef) (ht : σ.trace = 1)
    {B Z P : Matrix ι ι ℂ} {ε : ℝ} (hB : ‖B‖ ≤ 1)
    (hZ : IsStarProjection Z) (hP : IsStarProjection P) (he : ‖B * Z - P‖ ≤ ε) :
    (σ * (Bᴴ * B)).trace.re ≤
      3 * ((σ * P).trace.re + ε ^ 2 + (1 - (σ * Z).trace.re)) := by
  have hsq (W : Matrix ι ι ℂ) (hw : IsStarProjection W) : Wᴴ * W = W := by
    rw [← star_eq_conjTranspose, hw.isSelfAdjoint.star_eq, hw.isIdempotentElem.eq]
  have hd := hσ.re_trace_mul_conjTranspose_mul_self_mul_le (B * Z - P) 1
  rw [Matrix.mul_one, Matrix.mul_one, conjTranspose_one, Matrix.mul_one, ht,
    Complex.one_re, mul_one] at hd
  have hbp := hσ.re_trace_mul_conjTranspose_mul_self_mul_le B (1 - Z)
  have hp : 0 ≤ (σ * ((1 - Z)ᴴ * (1 - Z))).trace.re :=
    (Complex.nonneg_iff.mp (hσ.trace_mul_nonneg (posSemidef_conjTranspose_mul_self _))).1
  have hz := hbp.trans (mul_le_of_le_one_left hp (pow_le_one₀ (norm_nonneg B) hB))
  rw [hsq _ hZ.one_sub, Matrix.mul_sub σ, Matrix.mul_one, trace_sub, ht, Complex.sub_re,
    Complex.one_re] at hz
  have h := hσ.re_trace_sq_add_three_le P (B * Z - P) (B * (1 - Z))
  rw [show P + (B * Z - P) + B * (1 - Z) = B by
    rw [Matrix.mul_sub, Matrix.mul_one]; abel, hsq _ hP] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add le_rfl (hd.trans (pow_le_pow_left₀ (norm_nonneg _) he 2))) hz)
    (by norm_num))

end Matrix
