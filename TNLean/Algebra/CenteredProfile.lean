/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Tactic.Linarith

/-!
# Centering a profile on a finite region

We use unnormalized sums, so the contribution of a region to a
Dirichlet form is its variance times its size. The fourth-moment
coefficient controls arbitrary fixed-size samples via the kurtosis
bound.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ComplexConjugate Real

namespace Finset

variable {V : Type*} {D : Finset V} {z : V → ℂ}

/-- Sum of squared deviations from the local mean. -/
def centeredSumSq (D : Finset V) (z : V → ℂ) : ℝ :=
  ∑ i ∈ D, ‖z i - D.expect z‖ ^ 2

/-- Fourth-moment cost for a sample without replacement, in the same
units as the sum of squared deviations. -/
def fourthMomentCost (D : Finset V) (z : V → ℂ) : ℝ :=
  √(max (D.card * ∑ i ∈ D, ‖z i - D.expect z‖ ^ 4) (3 * (D.centeredSumSq z) ^ 2))

theorem sum_sub_expect_eq_zero {M : Type*} [AddCommGroup M] [Module ℚ≥0 M]
    (D : Finset V) (f : V → M) : ∑ i ∈ D, (f i - D.expect f) = 0 := by
  rw [sum_sub_distrib, sum_const, card_smul_expect, sub_self]

theorem centeredSumSq_nonneg (D : Finset V) (z : V → ℂ) : 0 ≤ D.centeredSumSq z :=
  sum_nonneg fun _ _ ↦ sq_nonneg _

theorem fourthMomentCost_sq (D : Finset V) (z : V → ℂ) :
    (D.fourthMomentCost z) ^ 2 =
      max (D.card * ∑ i ∈ D, ‖z i - D.expect z‖ ^ 4) (3 * (D.centeredSumSq z) ^ 2) :=
  Real.sq_sqrt (le_max_of_le_right (by positivity))

private theorem centered_sum_norm_sub_sq (hz : ∑ i ∈ D, z i = 0) :
    ∑ i ∈ D, ∑ j ∈ D, ‖z i - z j‖ ^ 2 = 2 * D.card * ∑ i ∈ D, ‖z i‖ ^ 2 := by
  have h (i : V) : (∑ j ∈ D, (z i * conj (z j)).re) = 0 := by
    rw [← Complex.re_sum, ← mul_sum, ← map_sum, hz, map_zero, mul_zero, Complex.zero_re]
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, sum_sub_distrib,
    sum_add_distrib, ← mul_sum, h, mul_zero, sub_zero, sum_const, nsmul_eq_mul]
  ring

/-- Exact conversion to the ordered-pair Dirichlet form. -/
theorem sum_norm_sub_sq_eq (D : Finset V) (z : V → ℂ) :
    ∑ i ∈ D, ∑ j ∈ D, ‖z i - z j‖ ^ 2 = 2 * D.card * D.centeredSumSq z := by
  simpa only [sub_sub_sub_cancel_right, centeredSumSq] using centered_sum_norm_sub_sq
    (D := D) (z := fun i ↦ z i - D.expect z) (sum_sub_expect_eq_zero D z)

/-- An upper bound on the sum of squares and on the largest deviation
gives a simultaneous second- and fourth-moment bound. -/
theorem fourthMomentCost_le {B : ℝ} (hB : D.centeredSumSq z ≤ B)
    (hM : ∀ i ∈ D, D.card * ‖z i - D.expect z‖ ^ 2 ≤ 3 * B) :
    D.fourthMomentCost z ≤ √3 * B := by
  have h₀ := D.centeredSumSq_nonneg z
  have hb : 0 ≤ B := h₀.trans hB
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [fourthMomentCost_sq, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  refine max_le ?_ (by gcongr)
  refine le_trans ?_ (show 3 * B * D.centeredSumSq z ≤ 3 * B ^ 2 by
    rw [sq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left hB (by positivity))
  rw [centeredSumSq, mul_sum, mul_sum]
  refine sum_le_sum fun i hi ↦ ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (hM i hi)
    (sq_nonneg ‖z i - D.expect z‖))
  ring

end Finset
