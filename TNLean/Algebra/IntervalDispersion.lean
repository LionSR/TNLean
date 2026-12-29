/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases

/-!
# Dispersion on a finite interval

The positive eigenvalue of the kernel `(i-j)²/2` is half the sum
of the second moment and the square root of the fourth moment,
times the length. It is the sharp constant for the quadratic
variation of a Fourier intensity with unit total squared weight.
-/

@[expose] public section

noncomputable section

open Finset
open scoped Real

namespace IntervalDispersion

variable {L : ℕ}

/-- Centered coordinate, with spacing one. -/
def coord (i : Fin L) : ℝ := i.val - ((L : ℝ) - 1) / 2

/-- Mean squared radius of the interval. -/
def variance (L : ℕ) : ℝ := ((L : ℝ) ^ 2 - 1) / 12

/-- Root mean square of the squared radius. -/
def rms (L : ℕ) : ℝ := √(((L : ℝ) ^ 2 - 1) * (3 * (L : ℝ) ^ 2 - 7) / 240)

/-- Optimal coefficient of the quadratic dispersion. -/
def stiffness (L : ℕ) : ℝ := L * (variance L + rms L) / 2

theorem coord_sub (i j : Fin L) : coord i - coord j = (i.val : ℝ) - j.val := by
  simp only [coord, sub_sub_sub_cancel_right]

@[simp] theorem coord_rev (i : Fin L) : coord i.rev = - coord i := by
  rw [coord, coord, Fin.val_rev, Nat.cast_sub (by omega)]
  push_cast
  ring

theorem abs_coord_sub_le (i j : Fin L) : |coord i - coord j| ≤ (L : ℝ) - 1 := by
  rw [coord_sub, abs_le]
  have h (k : Fin L) : (k.val : ℝ) + 1 ≤ L := by exact_mod_cast k.isLt
  constructor <;>
    linarith [h i, h j, Nat.cast_nonneg (α := ℝ) i.val, Nat.cast_nonneg (α := ℝ) j.val]

/-- Sum a centered finite difference by its two boundary values. -/
theorem sum_centered_diff (L : ℕ) (f P : ℝ → ℝ)
    (h : ∀ x, f x = P (x + 1 / 2) - P (x - 1 / 2)) :
    ∑ i : Fin L, f (coord i) = P (L / 2) - P (-(L : ℝ) / 2) := by
  unfold coord
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ f ((i : ℝ) - ((L : ℝ) - 1) / 2))]
  calc
    _ = ∑ i ∈ range L, (P (((i + 1 : ℕ) : ℝ) - L / 2) - P ((i : ℝ) - L / 2)) := by
      refine sum_congr rfl fun i _ ↦ ?_
      rw [h, Nat.cast_add, Nat.cast_one]
      congr 2 <;> ring
    _ = _ := by
      rw [sum_range_sub (fun i ↦ P ((i : ℝ) - L / 2)), Nat.cast_zero]
      congr 2 <;> ring

theorem sum_coord (L : ℕ) : ∑ i : Fin L, coord i = 0 := by
  have h := Equiv.sum_comp (Fin.revPerm (n := L)) coord
  simp only [Fin.revPerm_apply, coord_rev, sum_neg_distrib] at h
  linarith

theorem sum_sq_coord (L : ℕ) : ∑ i : Fin L, coord i ^ 2 = L * variance L := by
  rw [sum_centered_diff L (· ^ 2) (fun x ↦ x ^ 3 / 3 - x / 12) (by intro x; ring)]
  unfold variance
  ring

theorem rms_sq (L : ℕ) :
    rms L ^ 2 = ((L : ℝ) ^ 2 - 1) * (3 * (L : ℝ) ^ 2 - 7) / 240 := by
  apply Real.sq_sqrt
  by_cases h : L < 2
  · interval_cases L <;> norm_num
  have ht : 2 ≤ (L : ℝ) := by exact_mod_cast (not_lt.mp h)
  exact div_nonneg (mul_nonneg (by nlinarith) (by nlinarith)) (by norm_num)

theorem sum_fourth_coord (L : ℕ) : ∑ i : Fin L, coord i ^ 4 = L * rms L ^ 2 := by
  rw [sum_centered_diff L (· ^ 4) (fun x ↦ x ^ 5 / 5 - x ^ 3 / 6 + 7 * x / 240)
    (by intro x; ring), rms_sq]
  ring

theorem sum_sq_coord_sub (L : ℕ) :
    ∑ i : Fin L, ∑ j : Fin L, (coord i - coord j) ^ 2 = 2 * L ^ 2 * variance L := by
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_coord, sum_sq_coord,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_zero]
  ring

theorem variance_pos (hL : 2 ≤ L) : 0 < variance L := by
  have ht : 2 ≤ (L : ℝ) := by exact_mod_cast hL
  unfold variance
  nlinarith

theorem variance_le_rms (hL : 2 ≤ L) : variance L ≤ rms L := by
  refine Real.le_sqrt_of_sq_le ?_
  have h : (2 : ℝ) ≤ L := by exact_mod_cast hL
  unfold variance
  linarith only [mul_nonneg (show 0 ≤ (L : ℝ) ^ 2 - 1 by nlinarith)
    (show 0 ≤ (L : ℝ) ^ 2 - 4 by nlinarith)]

theorem rms_pos (hL : 2 ≤ L) : 0 < rms L :=
  (variance_pos hL).trans_le (variance_le_rms hL)

/-- The fourth moment yields a strict uniform improvement away from two points. -/
theorem variance_mul_le_rms (hL : 3 ≤ L) : 6 / 5 * variance L ≤ rms L := by
  refine Real.le_sqrt_of_sq_le ?_
  have h : (3 : ℝ) ≤ L := by exact_mod_cast hL
  unfold variance
  linarith only [mul_nonneg (show 0 ≤ (L : ℝ) ^ 2 - 1 by nlinarith)
    (show 0 ≤ 3 * (L : ℝ) ^ 2 - 23 by nlinarith)]

theorem sum_sq_le_stiffness (hL : 2 ≤ L) : L * variance L ≤ stiffness L := by
  unfold stiffness
  linarith [mul_le_mul_of_nonneg_left (variance_le_rms hL) (Nat.cast_nonneg L : (0 : ℝ) ≤ L)]

theorem stiffness_pos (hL : 2 ≤ L) : 0 < stiffness L :=
  (mul_pos (by exact_mod_cast (by omega : 0 < L)) (variance_pos hL)).trans_le
    (sum_sq_le_stiffness hL)

end IntervalDispersion
