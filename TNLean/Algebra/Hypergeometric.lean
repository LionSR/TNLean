/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Hypergeometric averages and triangular inversion

The unnormalized transform sums the value assigned to the number of
marked sites in a region of size `L` over every placement of `j` marks.
Its action on affine sequences and its diagonal determine the first
possible departure from an affine sequence. These project lemmas are
used for finite-volume spectral bounds.
-/

@[expose] public section

noncomputable section

open Finset

namespace Hypergeometric

variable {N L j m : ℕ} {x y : ℕ → ℝ}

/-- Sum over placements of `j` marks among `N` sites, tested on `L` sites. -/
def total (N L j : ℕ) (x : ℕ → ℝ) : ℝ :=
  ∑ i ∈ range (j + 1), (L.choose i : ℝ) * (N - L).choose (j - i) * x i

@[simp]
theorem total_zero (N L : ℕ) (x : ℕ → ℝ) : total N L 0 x = x 0 := by
  simp [total]

theorem total_one (N L : ℕ) (x : ℕ → ℝ) :
    total N L 1 x = (↑(N - L) : ℝ) * x 0 + L * x 1 := by
  simp [total, sum_range_succ]

theorem total_two (N L : ℕ) (x : ℕ → ℝ) :
    total N L 2 x = ((N - L).choose 2 : ℝ) * x 0 +
      L * (↑(N - L) : ℝ) * x 1 + L.choose 2 * x 2 := by
  simp [total, sum_range_succ]

private theorem vandermonde (L d j : ℕ) :
    ∑ i ∈ range (j + 1), (L.choose i : ℝ) * d.choose (j - i) =
      ((L + d).choose j : ℝ) := by
  rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  push_cast
  rfl

theorem total_const (h : L ≤ N) (j : ℕ) (a : ℝ) :
    total N L j (fun _ ↦ a) = (N.choose j : ℝ) * a := by
  rw [total, ← sum_mul, vandermonde, Nat.add_sub_of_le h]

private theorem choose_mul_index (n i : ℕ) :
    (n.choose (i + 1) : ℝ) * (i + 1 : ℕ) = (n : ℝ) * (n - 1).choose i := by
  have h := Nat.choose_mul (n := n) (s := 1) (k := i + 1) (by omega)
  simp only [Nat.choose_one_right, Nat.add_sub_cancel] at h
  exact_mod_cast h

/-- Hypergeometric first moment without division by the sample count. -/
theorem total_index (h : L ≤ N) (j : ℕ) :
    total N L j Nat.cast * N = (N.choose j : ℝ) * j * L := by
  cases j with
  | zero => simp
  | succ j =>
    cases L with
    | zero =>
      rw [total, sum_range_succ']
      simp
    | succ L =>
      have H : total N (L + 1) (j + 1) Nat.cast =
          (L + 1 : ℕ) * ((N - 1).choose j : ℝ) := by
        rw [total, sum_range_succ', Nat.cast_zero, mul_zero, add_zero]
        have e : N - 1 = L + (N - (L + 1)) := by omega
        rw [e, ← vandermonde, mul_sum]
        refine sum_congr rfl fun i _ ↦ ?_
        rw [Nat.add_sub_add_right, mul_right_comm, choose_mul_index, Nat.add_sub_cancel, mul_assoc]
      rw [H, choose_mul_index]
      ring

/-- A slope in the sample count is multiplied by `L/N`. -/
theorem total_affine (h : L ≤ N) (hn : 0 < N) (j : ℕ) (a b : ℝ) :
    total N L j (fun i ↦ a + i * b) =
      (N.choose j : ℝ) * (a + j * (L : ℝ) / N * b) := by
  have he : total N L j (fun i ↦ a + i * b) =
      total N L j (fun _ ↦ a) + total N L j Nat.cast * b := by
    simp only [total, mul_add, sum_add_distrib, sum_mul, mul_assoc]
  rw [he, total_const h]
  have hp : 0 < (N : ℝ) := by exact_mod_cast hn
  field_simp
  linear_combination b * total_index h j

/-- Triangular inversion up to the first unmatched layer. Rows beyond
the local dimension are covered too, since their diagonal vanishes. -/
theorem total_sub_of_eq_below (h : ∀ i < m, total N L i x = total N L i y) :
    total N L m x - total N L m y = (L.choose m : ℝ) * (x m - y m) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    have he : ∀ i < m, (L.choose i : ℝ) * (N - L).choose (m - i) * x i =
        (L.choose i : ℝ) * (N - L).choose (m - i) * y i := by
      intro i hi
      have hz := ih i hi (fun j hj ↦ h j (hj.trans hi))
      rw [h i hi, sub_self] at hz
      rw [← sub_eq_zero, ← mul_sub, mul_right_comm, ← hz, zero_mul]
    rw [total, total, sum_range_succ, sum_range_succ, sum_congr rfl
      (fun i hi ↦ he i (mem_range.mp hi)), Nat.sub_self, Nat.choose_zero_right, Nat.cast_one,
      mul_one, add_sub_add_left_eq_sub, mul_sub]

end Hypergeometric
