/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.PVBS.WState.Asymptotics
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The discrete correction to the window stiffness

The first correction to the quadratic stiffness per site is a constant
shift. The remainder has an exact positive expression obtained by taking
the conjugate of a square root. These are project results.
-/

@[expose] public section

noncomputable section

open Filter Real
open scoped Topology

namespace MPSTensor.WState

open Dicke

variable {N L n k : ℕ} [NeZero N] [NeZero n] {x y : ℝ}


open IntervalDispersion

/-- The coefficient of `L/N²` in the sharp fixed-length estimate. -/
def windowStiffness (L : ℕ) : ℝ := π ^ 2 * stiffness L / L

/-- Limiting lattice shift in the square of the length. -/
def latticeShift : ℝ := (5 - √5) / 2

theorem windowStiffness_pos (hL : 2 ≤ L) : 0 < windowStiffness L := by
  unfold windowStiffness
  have := stiffness_pos hL
  have : 0 < L := by omega
  positivity

theorem continuumStiffness_bounds :
    0.962 < continuumStiffness ∧ continuumStiffness < 0.963 := by
  have hu : √5 < 2.237 := by rw [sqrt_lt' (by norm_num)]; norm_num
  have hl : 2.23606 < √5 := by rw [lt_sqrt (by norm_num)]; norm_num
  constructor
  · refine lt_of_lt_of_le (b := 3.1415 ^ 2 * ((1 + 3 / (2.237 : ℝ)) / 24)) (by norm_num) ?_
    unfold continuumStiffness
    gcongr
    exact pi_gt_d4.le
  refine lt_of_le_of_lt (b := 3.141593 ^ 2 * ((1 + 3 / (2.23606 : ℝ)) / 24)) ?_ (by norm_num)
  unfold continuumStiffness
  gcongr
  exact pi_lt_d6.le

theorem latticeShift_bounds : 0 < latticeShift ∧ latticeShift < 1.382 := by
  unfold latticeShift
  have h₁ : √5 < 3 := by rw [sqrt_lt' (by norm_num)]; norm_num
  have h₂ : 2.236 < √5 := by rw [lt_sqrt (by norm_num)]; norm_num
  constructor <;> linarith

private def tangent (L : ℕ) : ℝ := ((L : ℝ) ^ 2 - 5 / 3) / (4 * √5)

private theorem tangent_mul (L : ℕ) :
    (tangent L - rms L) * (tangent L + rms L) = 1 / 180 := by
  rw [mul_comm, ← sq_sub_sq, tangent, div_pow, mul_pow, sq_sqrt (by norm_num), rms_sq]
  ring

private theorem half_le_sum (hL : 2 ≤ L) : 1 / 2 ≤ tangent L + rms L := by
  have hl : 2 ≤ (L : ℝ) := by exact_mod_cast hL
  have h : 1 / 4 ≤ variance L := by unfold variance; nlinarith
  have hp : 1 / 4 ≤ tangent L := by
    rw [tangent, le_div_iff₀ (by positivity)]
    have hs : √5 < 7 / 3 := by rw [sqrt_lt' (by norm_num)]; norm_num
    nlinarith
  linarith [variance_le_rms hL]

/-- **Exact lattice correction.** The positive remainder after the first
constant term is of order `1/L²`. -/
theorem windowStiffness_error (hL : 2 ≤ L) :
    (continuumStiffness * ((L : ℝ) ^ 2 - latticeShift) - windowStiffness L) *
      (((L : ℝ) ^ 2 - 5 / 3) / (4 * √5) + rms L) = π ^ 2 / 360 := by
  have hl : 0 < L := by omega
  have he : continuumStiffness * ((L : ℝ) ^ 2 - latticeShift) - windowStiffness L =
      π ^ 2 / 2 * (tangent L - rms L) := by
    unfold continuumStiffness windowStiffness tangent latticeShift stiffness variance
    field_simp
    linarith only [sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  rw [he, mul_assoc]
  change π ^ 2 / 2 * ((tangent L - rms L) * (tangent L + rms L)) = _
  rw [tangent_mul]
  ring

/-- Two simple shifts valid down to length two. -/
theorem windowStiffness_bounds (hL : 2 ≤ L) :
    continuumStiffness * ((L : ℝ) ^ 2 - 36 / 25) < windowStiffness L ∧
      windowStiffness L < continuumStiffness * ((L : ℝ) ^ 2 - latticeShift) := by
  have he := windowStiffness_error hL
  have hp := half_le_sum hL
  have hq : 0 < tangent L + rms L := by linarith
  change (_ - _) * (tangent L + rms L) = _ at he
  have hv := (mul_pos_iff_of_pos_right hq).mp (he.trans_gt (by positivity))
  refine ⟨?_, sub_pos.mp hv⟩
  have hu := mul_le_mul_of_nonneg_left hp hv.le
  have hs := mul_lt_mul_of_pos_left latticeShift_bounds.2 continuumStiffness_pos
  have ht := pow_le_pow_left₀ pi_pos.le pi_lt_d4.le 2
  linarith only [hu, he, hs, ht, continuumStiffness_bounds.1]

theorem windowStiffness_lt (hL : 2 ≤ L) :
    windowStiffness L < continuumStiffness * (L : ℝ) ^ 2 :=
  (windowStiffness_bounds hL).2.trans (mul_lt_mul_of_pos_left
    (sub_lt_self _ latticeShift_bounds.1) continuumStiffness_pos)

/-- Extract the limiting shift without a Taylor approximation. -/
theorem tendsto_latticeShift :
    Tendsto (fun L : ℕ ↦ (L : ℝ) ^ 2 - windowStiffness L / continuumStiffness)
      atTop (𝓝 latticeShift) := by
  have h₂ := (tendsto_pow_atTop (α := ℝ) (by decide : 2 ≠ 0)).comp
    tendsto_natCast_atTop_atTop
  have ht : Tendsto tangent atTop atTop := by
    unfold tangent
    simp only [sub_eq_add_neg]
    exact (h₂.atTop_add (tendsto_const_nhds (x := -(5 / 3 : ℝ)))).atTop_div_const (by positivity)
  have hr := ht.atTop_add_nonneg (g := rms) (fun _ ↦ Real.sqrt_nonneg _)
  have hf := ((hr.const_div_atTop (π ^ 2 / 360)).div_const continuumStiffness).const_add
    latticeShift
  rw [zero_div, add_zero] at hf
  refine hf.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with L hl
  have hp : 0 < tangent L + rms L := by linarith only [half_le_sum hl]
  have := continuumStiffness_pos
  have he := windowStiffness_error hl
  change (_ - _) * (tangent L + rms L) = _ at he
  field_simp
  linarith only [he]

end MPSTensor.WState
