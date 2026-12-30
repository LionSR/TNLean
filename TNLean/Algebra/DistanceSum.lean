/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Sum of distances on an integer interval

The first moment of the distance between two independent points
enters the overlap calculation for translated windows.
-/

@[expose] public section

open Finset

private theorem sum_truncated_sub (d : ℕ) :
    6 * ∑ i ∈ range d, ∑ j ∈ range d, ((i - j : ℕ) : ℝ) =
      (d : ℝ) ^ 3 - d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have he : ∑ j ∈ range (d + 1), ((d - j : ℕ) : ℝ) =
        ∑ j ∈ range (d + 1), (j : ℝ) := by
      simpa only [Nat.add_sub_cancel] using
        sum_range_reflect (fun j ↦ (j : ℝ)) (d + 1)
    have hr (i : ℕ) (hi : i ∈ range d) :
        ∑ j ∈ range (d + 1), ((i - j : ℕ) : ℝ) =
          ∑ j ∈ range d, ((i - j : ℕ) : ℝ) := by
      rw [sum_range_succ, Nat.sub_eq_zero_of_le (mem_range.mp hi).le, Nat.cast_zero, add_zero]
    have ht := congrArg (Nat.cast : ℕ → ℝ) (sum_range_id_mul_two (d + 1))
    rw [Nat.add_sub_cancel] at ht
    push_cast at ht
    rw [sum_range_succ, he, sum_congr rfl hr, Nat.cast_succ]
    linear_combination ih + 3 * ht

/-- Sum of absolute differences on an interval, counting ordered pairs. -/
theorem Fin.sum_distance (d : ℕ) :
    ∑ i : Fin d, ∑ j : Fin d, ((i.val - j.val + (j.val - i.val) : ℕ) : ℝ) =
      d * ((d : ℝ) ^ 2 - 1) / 3 := by
  have he : 6 * ∑ i : Fin d, ∑ j : Fin d, ((i.val - j.val : ℕ) : ℝ) =
      (d : ℝ) ^ 3 - d := by
    have hs (i : Fin d) := Fin.sum_univ_eq_sum_range (fun j ↦ ((i.val - j : ℕ) : ℝ)) d
    simp_rw [hs]
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ ∑ j ∈ range d, ((i - j : ℕ) : ℝ)) d]
    exact sum_truncated_sub d
  simp only [Nat.cast_add, sum_add_distrib]
  rw [sum_comm (f := fun i j : Fin d ↦ ((j.val - i.val : ℕ) : ℝ))]
  linear_combination he / 3

/-- The largest row sum is attained at either endpoint. Reflecting
the summation index bounds each pair of distances by the diameter. -/
theorem Fin.sum_distance_le (d : ℕ) (i : Fin d) :
    2 * ∑ j : Fin d, ((i.val - j.val + (j.val - i.val) : ℕ) : ℝ) ≤
      d * ((d : ℝ) - 1) := by
  let F (j : Fin d) : ℝ := ((i.val - j.val + (j.val - i.val) : ℕ) : ℝ)
  have he : ∑ j, F (Fin.rev j) = ∑ j, F j := Equiv.sum_comp Fin.revPerm F
  change 2 * ∑ j, F j ≤ _
  rw [two_mul]
  conv_lhs => rhs; rw [← he]
  rw [← sum_add_distrib]
  have hr (j : Fin d) : F j + F (Fin.rev j) ≤ (d : ℝ) - 1 := by
    unfold F
    rw [← Nat.cast_add, le_sub_iff_add_le, ← Nat.cast_one, ← Nat.cast_add]
    exact Nat.cast_le.mpr (by simp only [Fin.val_rev]; omega)
  exact (sum_le_sum (s := univ) fun j _ ↦ hr j).trans_eq (by
    simp only [sum_const, nsmul_eq_mul])
