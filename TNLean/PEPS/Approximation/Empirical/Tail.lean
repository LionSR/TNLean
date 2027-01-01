/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Empirical.Bandwidth

/-!
# Moving a tail test past a narrow operator

A vector near the center cannot contribute to the distant tail
under an operator with small shift. The identity below is exact,
even if the operator kills almost the entire vector.
-/

@[expose] public section

open Matrix Adiabatic
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace TNLean.PEPS.Approximation.Empirical

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A X : Matrix ι ι ℂ} {b r s : ℝ}

/-- Keep the measurement values of magnitude strictly above `r`. -/
noncomputable def tail (A : Matrix ι ι ℂ) (r : ℝ) : Matrix ι ι ℂ :=
  cfc (fun x : ℝ ↦ if |x| ≤ r then (0 : ℝ) else 1) A

theorem norm_tail (A : Matrix ι ι ℂ) (r : ℝ) : ‖tail A r‖ ≤ 1 := by
  apply norm_cfc_le zero_le_one
  intro x _
  split <;> simp

theorem norm_body (hA : A.IsHermitian) (hr : 0 ≤ r) : ‖A - A * tail A r‖ ≤ r := by
  unfold tail
  nth_rw 1 2 [← cfc_id' ℝ A hA.isSelfAdjoint]
  rw [← cfc_mul _ _ A (A.finite_real_spectrum.continuousOn _)
    (A.finite_real_spectrum.continuousOn _),
    ← cfc_sub _ _ A (A.finite_real_spectrum.continuousOn _)
    (A.finite_real_spectrum.continuousOn _)]
  apply norm_cfc_le hr
  intro x _
  split
  · simpa using ‹|x| ≤ r›
  · simpa using hr

/-- To reach the tail beyond `s` from the body of radius `r` requires
a shift larger than `s-r`. -/
theorem Shift.tail_eq (h : Shift A X b) (hA : A.IsHermitian) (hs : r + b ≤ s) :
    tail A s * X = tail A s * X * tail A r := by
  apply sub_eq_zero.mp
  refine zero_of_blocks hA fun x hx y hy ↦ ?_
  unfold tail
  rw [mul_sub, sub_mul, ← Matrix.mul_assoc, point_mul_cfc,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, point_mul_cfc,
    Matrix.mul_assoc _ (cfc _ A) (pointProj A y), cfc_mul_point]
  by_cases he : |x| ≤ s
  · simp [he]
  by_cases hf : |y| ≤ r
  · have hg : b < |x - y| := by
      have := abs_sub_abs_le_abs_sub x y
      linarith
    simp only [he, hf, ite_false, ite_true, one_smul, zero_smul, mul_zero,
      h x hx y hy hg, sub_zero]
  · simp [hf]

end TNLean.PEPS.Approximation.Empirical
