/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# A projection from centered columns

When the columns sum to zero and each diagonal Gram entry exceeds
the other entries of its row by the same amount, the normalized
column covariance is a projection of rank one less than the column
count. This version does not require an orthonormal basis for the
mean-zero subspace.
-/

@[expose] public section

noncomputable section

open Finset
open scoped ComplexOrder MatrixOrder

namespace Matrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  {X : Matrix ι κ ℂ} {g : ℝ}

/-- Exact Gram matrix of a centered system with constant row differences. -/
theorem centered_gram (hs : ∀ a, ∑ i, X a i = 0)
    (hd : ∀ i j, i ≠ j → (Xᴴ * X) i j = (Xᴴ * X) i i - (g : ℂ))
    [DecidableEq κ] (i j : κ) :
    (Xᴴ * X) i j = (if i = j then (g : ℂ) else 0) - g / (Fintype.card κ : ℂ) := by
  have he (l : κ) : (Xᴴ * X) i l =
      (if i = l then (g : ℂ) else 0) + ((Xᴴ * X) i i - g) := by
    by_cases h : i = l
    · subst l; simp
    simp [h, hd i l h]
  have h0 : ∑ l, (Xᴴ * X) i l = 0 := by
    simp only [Matrix.mul_apply]
    rw [sum_comm]
    simp [← mul_sum, hs]
  rw [sum_congr rfl fun l _ ↦ he l, sum_add_distrib, sum_const, nsmul_eq_mul, card_univ,
    sum_ite_eq, ite_eq_left (mem_univ _)] at h0
  have : Nonempty κ := ⟨i⟩
  have hn : (Fintype.card κ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  rw [he j]
  field_simp
  linear_combination h0

/-- Normalized covariance of the centered columns. -/
def columnProjection (X : Matrix ι κ ℂ) (g : ℝ) : Matrix ι ι ℂ :=
  g⁻¹ • (X * Xᴴ)

/-- The normalization gives an orthogonal projection. -/
theorem isStarProjection_columnProjection (hs : ∀ a, ∑ i, X a i = 0)
    (hd : ∀ i j, i ≠ j → (Xᴴ * X) i j = (Xᴴ * X) i i - (g : ℂ))
    (hg : 0 < g) : IsStarProjection (columnProjection X g) := by
  classical
  have he : X * (Xᴴ * X) = g • X := by
    ext a j
    rw [Matrix.mul_apply]
    simp only [centered_gram hs hd, mul_sub, sum_sub_distrib,
      ← sum_mul, hs, sub_zero, mul_ite, mul_zero, sum_ite_eq',
      mem_univ, ↓reduceIte, Matrix.smul_apply, Complex.real_smul, mul_comm]
  constructor
  · rw [IsIdempotentElem, columnProjection, Matrix.smul_mul, Matrix.mul_smul,
      ← Matrix.mul_assoc, Matrix.mul_assoc X Xᴴ X, he, Matrix.smul_mul, smul_smul, smul_smul,
      mul_assoc, inv_mul_cancel₀ hg.ne', mul_one]
  · exact ((isHermitian_mul_conjTranspose_self X).smul (IsSelfAdjoint.all _)).isSelfAdjoint

/-- The trace counts independent fluctuations. -/
theorem trace_columnProjection [Nonempty κ] (hs : ∀ a, ∑ i, X a i = 0)
    (hd : ∀ i j, i ≠ j → (Xᴴ * X) i j = (Xᴴ * X) i i - (g : ℂ))
    (hg : 0 < g) :
    (columnProjection X g).trace = (Fintype.card κ : ℂ) - 1 := by
  classical
  have hn : (Fintype.card κ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have hg' : (g : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hg.ne'
  rw [columnProjection, trace_smul, trace_mul_comm, trace]
  simp only [diag_apply, centered_gram hs hd, ↓reduceIte, sum_const, card_univ,
    nsmul_eq_mul, Complex.real_smul, Complex.ofReal_inv]
  field_simp

end Matrix
