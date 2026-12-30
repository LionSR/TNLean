/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.PVBS.WState.UniformConstruction
public import TNLean.MPS.Examples.PVBS.WState.LongBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# A uniform lower bound with the discrete correction

For lengths up to two thirds of the ring use the uniform sine
construction. On longer intervals counting omissions is stronger.
These are project estimates, without divisibility conditions.
-/

@[expose] public section

noncomputable section

open Matrix Finset ManyBody ManyBody.Fermion SpinChain Fin.CommRing
open scoped ComplexOrder MatrixOrder

namespace MPSTensor.WState

open Dicke IntervalDispersion Real

variable {N L : ℕ} [NeZero N]

/-- On the last third of the range the elementary construction gives
at least three quarters of the normalized cubic law. -/
theorem maximumGap_cubic_long (hL : L ≤ N) (hn : 2 * N ≤ 3 * L) :
    3 / 4 * ((L : ℝ) ^ 3 / (N : ℝ) ^ 2) ≤ maximumGap N 1 L := by
  have hp : 0 < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hl : (L : ℝ) ≤ N := Nat.cast_le.mpr hL
  have h : 2 * (N : ℝ) ≤ 3 * L := by exact_mod_cast hn
  refine le_trans ?_ (maximumGap_long_lower hL)
  unfold longGap
  field_simp
  linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) L)
    (mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 2 * (N : ℝ) - L by linarith))]

/-- Uniform constructive bound, retaining the discrete second moment. -/
theorem maximumGap_cubic_discrete (hL : 2 ≤ L) (hN : L ≤ N) :
    7 / 10 * (1 - 1 / (L : ℝ) ^ 2) * ((L : ℝ) ^ 3 / (N : ℝ) ^ 2) ≤
      maximumGap N 1 L := by
  rcases le_total (2 * N) (3 * L) with h | h
  · refine le_trans ?_ (maximumGap_cubic_long hN h)
    exact mul_le_mul_of_nonneg_right (by linarith [show 0 ≤ 1 / (L : ℝ) ^ 2 by positivity])
      (by positivity)
  have hp : 0 < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hl : 2 ≤ (L : ℝ) := by exact_mod_cast hL
  have hc : 3 * (L : ℝ) ≤ 2 * N := by exact_mod_cast h
  have hu : (π / N * L) ^ 2 ≤ 40 / 9 := by
    have ht : π / N * L ≤ 3.15 * (2 / 3) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hp]
      linarith only [mul_le_mul_of_nonneg_right pi_lt_d2.le (Nat.cast_nonneg (α := ℝ) L), hc]
    linarith only [pow_le_pow_left₀ (by positivity) ht 2]
  have hb : 23 / 27 ≤ 1 - (2 * (L : ℝ) ^ 2 - 3) * (π / N) ^ 2 / 60 := by
    linarith only [hu, sq_nonneg (π / (N : ℝ))]
  have hd : 0 ≤ 1 - 1 / (L : ℝ) ^ 2 := sub_nonneg.mpr
    (div_le_one_of_le₀ (by nlinarith) (sq_nonneg _))
  have ht : 7 / 10 ≤ π ^ 2 / 12 * (1 - (2 * (L : ℝ) ^ 2 - 3) * (π / N) ^ 2 / 60) := by
    refine le_trans (b := (3.1415 ^ 2 / 12) * (23 / 27)) (by norm_num) ?_
    gcongr
    exact pi_gt_d4.le
  refine le_trans ?_ (maximumGap_uniform_lower hL hN)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [mul_right_comm (π ^ 2 / 12)]
  exact mul_le_mul_of_nonneg_right ht hd

end MPSTensor.WState
