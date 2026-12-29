/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.Algebra.RealQuadraticForm
import Mathlib.Algebra.Order.Chebyshev

/-!
# A rank-one comparison for a positive contraction

Two quadratic form inequalities remove the unknown matrix from
a bound involving the constant vector and one test vector. The
resulting condition is the secular inequality for the difference
of two rank-one matrices. This proof only completes squares.
-/

@[expose] public section

noncomputable section

open Finset
open scoped ComplexOrder MatrixOrder

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X : Matrix ι ι ℂ}

private theorem rank_one_comparison (hp : 0 ≤ X) (hu : X ≤ 1)
    (f : ι → ℝ) (a b d z : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (b * z ^ 2 - a * d ^ 2) * (a * X.realForm (fun _ ↦ 1) - b * X.realForm f) ≤
      a * b * ∑ i, (z - d * f i) ^ 2 := by
  let p (i : ι) := z - d * f i
  let q (i : ι) := a * d - b * z * f i
  have he : (b * z ^ 2 - a * d ^ 2) * (a * X.realForm (fun _ ↦ 1) - b * X.realForm f) =
      a * b * X.realForm p - X.realForm q := by
    simp only [p, q, realForm_eq_sum, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
  rw [he]
  refine (sub_le_self _ (realForm_nonneg hp q)).trans ?_
  have ht := realForm_mono hu p
  rw [realForm_one] at ht
  exact mul_le_mul_of_nonneg_left ht (by positivity)

private theorem rank_one_algebra {n t a b z u s r δ : ℝ}
    (hn : t < n) (ht : 0 < t) (ha : 0 < a) (hb : 0 < b)
    (hz : z ^ 2 ≤ n * u)
    (he : (n - t) * (b * u + a * t) < b * z ^ 2)
    (hr : b * r ≤ a * (s - δ))
    (h : (b * z ^ 2 - a * (n - t) ^ 2) * (a * s - b * r) ≤
      a * b * (n * z ^ 2 - 2 * z * (n - t) * z + (n - t) ^ 2 * u)) :
    δ < t := by
  have hd := sub_nonneg.mpr hn.le
  have hx : a * (n - t) ^ 2 < b * z ^ 2 := by
    apply lt_of_mul_lt_mul_left _ ht.le
    linarith only [mul_lt_mul_of_pos_left he (ht.trans hn),
      mul_le_mul_of_nonneg_left hz (mul_nonneg hd hb.le),
      mul_nonneg (mul_nonneg ha.le hd) (sq_nonneg t)]
  have hd' := sub_pos.mpr hn
  apply lt_of_mul_lt_mul_left _ (mul_pos ha (sub_pos.mpr hx)).le
  linarith only [h, mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr hx.le),
    mul_lt_mul_of_pos_left he (mul_pos ha hd')]

/-- A scalar test for an upper bound. Here `f` is any real profile
and `a,b` allow the trial normalization to remain unexpanded. -/
theorem realForm_const_lt_of_profile (hp : 0 ≤ X) (hu : X ≤ 1)
    (f : ι → ℝ) {t a b δ : ℝ} (ht : 0 < t) (hn : t < Fintype.card ι)
    (ha : 0 < a) (hb : 0 < b)
    (he : (Fintype.card ι - t) * (b * ∑ i, f i ^ 2 + a * t) < b * (∑ i, f i) ^ 2)
    (hr : b * X.realForm f ≤ a * (X.realForm (fun _ ↦ 1) - δ)) :
    δ < t := by
  have hz := sq_sum_le_card_mul_sum_sq (s := univ) (f := f)
  rw [card_univ] at hz
  refine rank_one_algebra hn ht ha hb hz he hr ?_
  have hh := rank_one_comparison hp hu f a b (Fintype.card ι - t) (∑ i, f i) ha hb
  simp only [sub_sq, mul_pow, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul,
    card_univ, ← mul_sum] at hh
  linarith only [hh]

end Matrix
