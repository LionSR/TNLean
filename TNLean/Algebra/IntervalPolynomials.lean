/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Edge sums for a capped parabola

We use two power sums and three iterated power sums. The formulas
include the empty case. A truncated natural subtraction describes
the ends of an interval without separate indexing conventions.
-/

@[expose] public section

noncomputable section

open Real Finset

namespace IntervalTrial

variable {N d L : ℕ}

/-- Sum a function read backwards from `d-1` and padded with zeros. -/
theorem sum_reversed (F : ℕ → ℝ) (h : F 0 = 0) (hd : d ≤ L) :
    (∑ i : Fin L, F (d - 1 - i.val)) = ∑ i ∈ range d, F i := by
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ F (d - 1 - i)) L]
  refine (sum_subset (range_mono hd) ?_).symm.trans ?_
  · intro i _ hi
    have := not_lt.mp (mt mem_range.mpr hi)
    rw [Nat.sub_eq_zero_of_le (by omega), h]
  simpa only [Nat.sub_sub, add_comm 1] using sum_range_reflect F d

/-- Sum a function read backwards from `d` through `1`. -/
theorem sum_descending (F : ℕ → ℝ) (h : F 0 = 0) (hd : d ≤ L) :
    (∑ i : Fin L, F (d - i.val)) = ∑ i ∈ range d, F (i + 1) := by
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ F (d - i)) L]
  have he : (∑ i ∈ range d, F (d - i)) = ∑ i ∈ range d, F (i + 1) := by
    rw [← sum_range_reflect (fun i ↦ F (i + 1)) d]
    exact sum_congr rfl fun i hi ↦ congrArg F (by rw [mem_range] at hi; omega)
  refine (sum_subset (range_mono hd) ?_).symm.trans he
  intro i _ hi
  rw [Nat.sub_eq_zero_of_le (not_lt.mp (mt mem_range.mpr hi)), h]

/-- Partial sum of squares through `n-1`. -/
def s₂ (n : ℕ) : ℝ := n * ((n : ℝ) - 1) * (2 * (n : ℝ) - 1) / 6

/-- Partial sum of fourth powers through `n-1`. -/
def s₄ (n : ℕ) : ℝ :=
  n * ((n : ℝ) - 1) * (2 * (n : ℝ) - 1) * (3 * (n : ℝ) ^ 2 - 3 * n - 1) / 30

theorem sum_sq (n : ℕ) : (∑ i ∈ range n, (i : ℝ) ^ 2) = s₂ n := by
  induction n with
  | zero => simp [s₂]
  | succ n ih =>
    rw [sum_range_succ, ih]
    simp only [s₂, Nat.cast_succ]
    ring

theorem sum_fourth (n : ℕ) : (∑ i ∈ range n, (i : ℝ) ^ 4) = s₄ n := by
  induction n with
  | zero => simp [s₄]
  | succ n ih =>
    rw [sum_range_succ, ih]
    simp only [s₄, Nat.cast_succ]
    ring

theorem sum_s₂ (n : ℕ) : (∑ i ∈ range n, s₂ (i + 1)) =
    (n : ℝ) ^ 2 * ((n : ℝ) ^ 2 - 1) / 12 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    simp only [s₂, Nat.cast_succ]
    ring

theorem sum_s₄ (n : ℕ) : (∑ i ∈ range n, s₄ (i + 1)) =
    (n : ℝ) ^ 2 * ((n : ℝ) ^ 2 - 1) * (2 * (n : ℝ) ^ 2 - 3) / 60 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    simp only [s₄, Nat.cast_succ]
    ring

theorem sum_s₂_sq (n : ℕ) : (∑ i ∈ range n, s₂ (i + 1) ^ 2) =
    n * ((n : ℝ) ^ 2 - 1) * (4 * (n : ℝ) ^ 2 - 1) * (5 * (n : ℝ) ^ 2 - 6) / 1260 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    simp only [s₂, Nat.cast_succ]
    ring

end IntervalTrial
