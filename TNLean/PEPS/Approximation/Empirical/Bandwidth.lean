/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Empirical.LocalShift
import Mathlib.Tactic.Linarith

/-!
# Products add spectral shifts

A polynomial of degree `d` in an operator with shift `b` has
shift at most `d*b`. Only sums and products are needed below.
-/

@[expose] public section

open Matrix Adiabatic
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace TNLean.PEPS.Approximation.Empirical

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A X Y : Matrix ι ι ℂ} {b c : ℝ}

namespace Shift

theorem mono (h : Shift A X b) (hb : b ≤ c) : Shift A X c :=
  fun x hx y hy ht ↦ h x hx y hy (hb.trans_lt ht)

theorem sub (h : Shift A X b) (g : Shift A Y b) : Shift A (X - Y) b := by
  intro x hx y hy ht
  rw [mul_sub, sub_mul, h x hx y hy ht, g x hx y hy ht, sub_zero]

theorem smul (h : Shift A X b) (t : ℝ) : Shift A (t • X) b := by
  intro x hx y hy ht
  rw [mul_smul_comm, smul_mul_assoc, h x hx y hy ht, smul_zero]

theorem sum {α : Type*} {s : Finset α} {f : α → Matrix ι ι ℂ}
    (h : ∀ i ∈ s, Shift A (f i) b) : Shift A (∑ i ∈ s, f i) b := by
  intro x hx y hy ht
  rw [Matrix.mul_sum, Matrix.sum_mul]
  exact Finset.sum_eq_zero fun i hi ↦ h i hi x hx y hy ht

theorem mul (h : Shift A X b) (g : Shift A Y c) (hA : A.IsHermitian) :
    Shift A (X * Y) (b + c) := by
  intro x hx y hy ht
  rw [← Matrix.mul_assoc, ← mul_one (pointProj A x * X), ← resolution hA,
    Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_mul]
  refine Finset.sum_eq_zero fun z hz ↦ ?_
  by_cases he : b < |x - z|
  · rw [h x hx z hz he, zero_mul, zero_mul]
  · have hg : c < |z - y| := by linarith [abs_sub_le x z y]
    rw [Matrix.mul_assoc _ _ Y, Matrix.mul_assoc, g z hz y hy hg, mul_zero]

theorem pow (h : Shift A X b) (hA : A.IsHermitian) (d : ℕ) :
    Shift A (X ^ d) (d * b) := by
  induction d with
  | zero =>
    rw [pow_zero]
    exact shift_of_commute hA (Commute.one_right _) (by simp)
  | succ d ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact ih.mul h hA

end Shift

end TNLean.PEPS.Approximation.Empirical
