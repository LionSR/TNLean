/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.PVBS.WState.StiffnessCorrection
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Upper comparison at small range

At short range, the sine trial pays for a quadratic correction in
the omitted length. At intermediate and long range we give a scalar
sufficient condition using only rational coefficients.
-/

@[expose] public section

noncomputable section

open Filter Real
open scoped Topology

namespace MPSTensor.WState

open Dicke

variable {N L n k : ℕ} [NeZero N] [NeZero n] {x y : ℝ}


open IntervalDispersion

/-- Interpolating denominator for the exact finite-window stiffness.
Here `d` is the number of omitted sites. -/
def gapDenominator (L : ℕ) (d : ℝ) : ℝ :=
  windowStiffness L + 2 * continuumStiffness * L * d + d ^ 2

theorem gapDenominator_pos (hl : 2 ≤ L) {d : ℝ} (hd : 0 ≤ d) :
    0 < gapDenominator L d := by
  unfold gapDenominator
  have := continuumStiffness_pos
  have := windowStiffness_pos hl
  positivity

private theorem short_scalar (hx : 0 < x) (hu : x ≤ 1 / 5) :
    (1 + π ^ 2 / 6 * x ^ 3) * (continuumStiffness + (1 - continuumStiffness) * (1 - x) ^ 2)
      < 1 := by
  have ha := continuumStiffness_bounds.2
  have hz : π ^ 2 / 6 * x ^ 2 < (1 - continuumStiffness) * (2 - x) := by
    have hb := mul_le_mul (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ pi_pos.le pi_lt_d4.le 2) (by norm_num : (0 : ℝ) ≤ 6))
      (pow_le_pow_left₀ hx.le hu 2) (by positivity) (by positivity)
    linarith only [hb, mul_nonneg (sub_nonneg.mpr ha.le) (sub_nonneg.mpr hu), ha, hu]
  have hh : continuumStiffness + (1 - continuumStiffness) * (1 - x) ^ 2 ≤ 1 := by
    have ht : (1 - x) ^ 2 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    linarith only [mul_le_mul_of_nonneg_left ht (show 0 ≤ 1 - continuumStiffness by linarith)]
  linarith only [mul_lt_mul_of_pos_right hz hx,
    mul_le_mul_of_nonneg_left hh (show 0 ≤ π ^ 2 / 6 * x ^ 3 by positivity)]

variable {δ : ℝ}

/-- Spectral comparison for short intervals under the same denominator
as in the finite aspect-ratio problem. -/
theorem gap_mul_denominator_short (h : AdmitsGap N 1 L δ) (hl : 2 ≤ L) (hu : 5 * L ≤ N) :
    δ * gapDenominator L ((N : ℝ) - L) < L * windowStiffness L := by
  have hp : 0 < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have hL : 0 < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hs : 5 * (L : ℝ) ≤ N := by exact_mod_cast hu
  have hn : L ≤ N := by omega
  have he := short_scalar (div_pos hL hp) ((div_le_iff₀ hp).mpr (by linarith))
  have hw : gapDenominator L ((N : ℝ) - L) ≤ (N : ℝ) ^ 2 *
      (continuumStiffness + (1 - continuumStiffness) * (1 - L / (N : ℝ)) ^ 2) := by
    unfold gapDenominator
    refine le_trans (add_le_add (add_le_add (windowStiffness_lt hl).le le_rfl) le_rfl) ?_
    field_simp
    linarith
  have hm := mul_le_mul (gap_le_stiffness_mul h hl hn) hw
    (gapDenominator_pos hl (sub_nonneg.mpr (Nat.cast_le.mpr hn))).le (by
      have := stiffness_pos hl
      positivity)
  refine hm.trans_lt ?_
  rw [windowStiffness]
  have ht := mul_lt_mul_of_pos_left he (mul_pos (sq_pos_of_pos pi_pos) (stiffness_pos hl))
  convert ht using 1 <;> field_simp

/-- Rational test sufficient for the stiffness estimate. -/
theorem gap_mul_denominator_of_test (h : AdmitsGap N 1 L δ) (hl : 2 ≤ L) (hn : L ≤ N)
    (ht : δ < L * ((L : ℝ) ^ 2 - 36 / 25) /
      ((N : ℝ) ^ 2 - 36 / 25 + ((N : ℝ) - L) ^ 2 / 25)) :
    δ * gapDenominator L ((N : ℝ) - L) < L * windowStiffness L := by
  have hp : 2 ≤ (N : ℝ) := by exact_mod_cast hl.trans hn
  rw [lt_div_iff₀ (by nlinarith [sq_nonneg ((N : ℝ) - L)])] at ht
  have hb := mul_lt_mul_of_pos_left ht continuumStiffness_pos
  have hw := mul_le_mul_of_nonneg_left (windowStiffness_bounds hl).1.le
    (sub_nonneg.mpr (h.le_range (NeZero.pos N) hn))
  have hc := mul_nonneg (mul_nonneg h.1.le (sq_nonneg ((N : ℝ) - L)))
    (show 0 ≤ continuumStiffness - 25 / 26 by linarith only [continuumStiffness_bounds.1])
  unfold gapDenominator
  linarith only [hb, hw, hc]

end MPSTensor.WState
