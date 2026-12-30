/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.Algebra.RealQuadraticForm

/-!
# A nearly constant trial vector for a positive contraction

The loss in testing a positive contraction on a perturbed constant
vector is controlled by its loss on the constant vector, the first
moment of the perturbation, and its squared norm. A completion of
squares in the complementary contraction keeps the error quadratic.
-/

@[expose] public section

noncomputable section

open Finset
open scoped ComplexOrder MatrixOrder

namespace Matrix

variable {ι : Type*} [Fintype ι] {A : Matrix ι ι ℂ} {d r : ℝ}

/-- Weighted Cauchy inequality for subtracting a vector from a
constant, with a free positive scale. -/
theorem realForm_sub_const_upper (hp : 0 ≤ A) (u : ι → ℝ) (hd : 0 ≤ d) (r : ℝ) :
    r * A.realForm (fun i ↦ d - u i) ≤
      (r * d ^ 2 + d * r ^ 2) * A.realForm (fun _ ↦ 1) + (r + d) * A.realForm u := by
  have he : (r * d ^ 2 + d * r ^ 2) * A.realForm (fun _ ↦ 1) + (r + d) * A.realForm u -
      r * A.realForm (fun i ↦ d - u i) = d * A.realForm (fun i ↦ r + u i) := by
    simp only [realForm_eq_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
  exact sub_nonneg.mp (he.ge.trans' (mul_nonneg hd (realForm_nonneg hp _)))

/-- Lower test on a positive contraction using only the first moment
of a perturbation between `0` and `d`. -/
theorem realForm_near_const_le [DecidableEq ι] (hp : 0 ≤ A) (hu : A ≤ 1)
    {u : ι → ℝ} (hd : 0 ≤ d) (hr : 0 ≤ r) (hb : ∀ i, u i ∈ Set.Icc 0 d) :
    let n : ℝ := Fintype.card ι
    r * d ^ 2 * n - (r * d ^ 2 + d * r ^ 2) * (n - A.realForm (fun _ ↦ 1)) -
        (2 * r * d + d ^ 2) * ∑ i, u i ≤
      r * A.realForm (fun i ↦ d - u i) := by
  intro n
  have h := realForm_sub_const_upper (sub_nonneg.mpr hu) u hd r
  have hs : ∑ i, u i ^ 2 ≤ d * ∑ i, u i := by
    rw [mul_sum]
    exact sum_le_sum fun i _ ↦ by rw [sq]; exact mul_le_mul_of_nonneg_right (hb i).2 (hb i).1
  have he : ∑ i, (d - u i) ^ 2 = n * d ^ 2 - 2 * d * ∑ i, u i + ∑ i, u i ^ 2 := by
    simp only [sub_sq, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, card_univ,
      ← mul_sum, n]
  simp only [realForm_sub, realForm_one, he, one_pow, sum_const, nsmul_eq_mul, card_univ,
    mul_one] at h
  unfold n at *
  linarith only [h, mul_le_mul_of_nonneg_left hs hd,
    mul_nonneg (add_nonneg hr hd) (realForm_nonneg hp u)]

end Matrix
