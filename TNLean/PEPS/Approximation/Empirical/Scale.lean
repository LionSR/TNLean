/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Calibrating the filter with a surface entropy bound

Write `m` for a patch side and `t` for an inverse accuracy parameter.
The entropy budget grows like `m`, the variances and spectral shifts
decay like `m⁻²`. A degree parameter `m*t²` suffices when `t⁴ ≤ m`.
-/

@[expose] public section

namespace TNLean.PEPS.Approximation.Empirical

variable {t m p H B V : ℝ}

private theorem width_cost (ht : 1 ≤ t) (hm : t ^ 4 ≤ m) (hH : 0 < H)
    (hb : 2 * p * B ≤ t) :
    p * (m * t ^ 2 * (2 * (B / m ^ 2))) ≤ (2 * H + 1) / t := by
  have ht' : 0 < t := by linarith
  have hm' : 0 < m := lt_of_lt_of_le (by positivity) hm
  calc
    _ = 2 * p * B * t ^ 2 / m := by field_simp
    _ ≤ t * t ^ 2 / m := by gcongr
    _ ≤ 1 / t := by rw [div_le_div_iff₀ hm' ht']; linarith
    _ ≤ _ := div_le_div_of_nonneg_right (by linarith) ht'.le

private theorem variance_cost (ht : 1 ≤ t) (hm : t ^ 4 ≤ m)
    (hV : 0 ≤ V) (hv : 8 * p * √V ≤ t) :
    p * √(m * t ^ 2 * (V / m ^ 2)) ≤ 1 / 8 := by
  have ht' : 0 < t := by linarith
  have hm' : 0 < m := lt_of_lt_of_le (by positivity) hm
  have hs : t ^ 2 ≤ √m := by
    exact Real.le_sqrt_of_sq_le (by linarith)
  rw [show m * t ^ 2 * (V / m ^ 2) = t ^ 2 * V / m by field_simp,
    Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq ht'.le,
    ← mul_div_assoc, div_le_iff₀ (by positivity : 0 < √m)]
  linarith [mul_le_mul_of_nonneg_right hv ht'.le]

private theorem tail_cost (ht : 1 ≤ t) (hm : t ^ 4 ≤ m) (hp : 0 ≤ p)
    (hH : 0 < H) (hn : 16 * p ≤ t ^ 2) :
    16 * p * Real.exp (4 * (H * m)) *
      Real.exp (m * t ^ 2 * -(((2 * H + 1) / t) ^ 2)) ^ 2 ≤ ((2 * H + 1) / t) ^ 2 := by
  have ht' : 0 < t := by linarith
  have hm' : 0 < m := lt_of_lt_of_le (by positivity) hm
  rw [sq (Real.exp _), ← Real.exp_add, mul_assoc, ← Real.exp_add]
  have he : 4 * (H * m) +
      (m * t ^ 2 * -(((2 * H + 1) / t) ^ 2) + m * t ^ 2 * -(((2 * H + 1) / t) ^ 2)) ≤ -m := by
    rw [show m * t ^ 2 * -(((2 * H + 1) / t) ^ 2) = -m * (2 * H + 1) ^ 2 by field_simp]
    nlinarith [mul_pos hm' hH, mul_nonneg hm'.le (sq_nonneg H)]
  refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (by positivity)).trans ?_
  rw [Real.exp_neg, ← div_eq_mul_inv, div_pow]
  calc
    _ ≤ t ^ 2 / m := div_le_div₀ (by positivity) hn hm'
      (by linarith [Real.add_one_le_exp m])
    _ ≤ 1 / t ^ 2 := by rw [div_le_div_iff₀ hm' (by positivity)]; linarith
    _ ≤ _ := div_le_div_of_nonneg_right (by nlinarith) (by positivity)

/-- The three scalar conditions for simultaneous extraction at every
sufficiently large patch side. -/
theorem scale (ht : 1 ≤ t) (hm : t ^ 4 ≤ m) (hp : 0 ≤ p) (hH : 0 < H)
    (hV : 0 ≤ V) (hb : 2 * p * B ≤ t) (hv : 8 * p * √V ≤ t) (hn : 16 * p ≤ t ^ 2) :
    let r := (2 * H + 1) / t
    let d := m * t ^ 2
    p * (d * (2 * (B / m ^ 2))) ≤ r ∧ p * √(d * (V / m ^ 2)) ≤ 1 / 8 ∧
      16 * p * Real.exp (4 * (H * m)) * Real.exp (d * -(r ^ 2)) ^ 2 ≤ r ^ 2 :=
  ⟨width_cost ht hm hH hb, variance_cost ht hm hV hv, tail_cost ht hm hp hH hn⟩

end TNLean.PEPS.Approximation.Empirical
