/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The logarithmic scale of the low-energy algorithm

The window lengths of the low-energy algorithm of Arad, Landau, Vazirani and Vidick,
arXiv:1602.08828v2, lines 1027–1041 and 1797–1805, are polynomials in the scale
`v = 1 + log m + log (1 / g) + log (1 + w)`, where `m` is the chain length, `g` the gap and `w`
a bandwidth. This file proves that `v ≥ 1`, and that a window of length `e ≤ K (1 + w) v^k / g`
has `log (m e²) ≤ (2 k + 2 + 2 log K) v`.
-/

@[expose] public section

namespace Real

/-- The logarithmic scale `1 + log m + log (1 / g) + log (1 + w)` is at least one. -/
theorem one_le_log_scale {m g w : ℝ} (hm : 1 ≤ m) (hg : 0 < g) (hg1 : g ≤ 1) (hw : 0 ≤ w) :
    1 ≤ 1 + log m + log (1 / g) + log (1 + w) := by
  have := log_nonneg hm
  have := log_nonneg ((one_le_div hg).mpr hg1)
  have := log_nonneg (by linarith : (1 : ℝ) ≤ 1 + w)
  linarith

/-- **Logarithm of a polynomial window count.** If `0 < e ≤ K (1 + w) v^k / g` for the
logarithmic scale `v = 1 + log m + log (1 / g) + log (1 + w)`, then
`log (m e²) ≤ (2 k + 2 + 2 log K) v`. -/
theorem log_mul_sq_le_of_le_log_scale {K m g w v e : ℝ} (k : ℕ) (hK : 1 ≤ K) (hm : 1 ≤ m)
    (hg : 0 < g) (hg1 : g ≤ 1) (hw : 0 ≤ w) (hv : v = 1 + log m + log (1 / g) + log (1 + w))
    (he : 0 < e) (heup : e ≤ K * (1 + w) * v ^ k / g) :
    log (m * e ^ 2) ≤ (2 * k + 2 + 2 * log K) * v := by
  have hv1 : 1 ≤ v := hv ▸ one_le_log_scale hm hg hg1 hw
  have hv0 : 0 < v := one_pos.trans_le hv1
  have hlogm := log_nonneg hm
  have hlogK := log_nonneg hK
  have hloge : log e ≤ log K + log (1 + w) + k * log v + log (1 / g) := by
    calc
      log e ≤ log (K * (1 + w) * v ^ k / g) := log_le_log he heup
      _ = _ := by
        rw [log_div (by positivity) hg.ne', log_mul (by positivity) (by positivity),
          log_mul (by positivity) (by positivity), log_pow, one_div, log_inv]
        ring
  have hlogv : k * log v ≤ k * v := mul_le_mul_of_nonneg_left (log_le_self hv0.le) k.cast_nonneg
  have hlogKv : log K ≤ log K * v := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hv1 hlogK
  have hlogg := log_nonneg ((one_le_div hg).mpr hg1)
  have hlogw := log_nonneg (by linarith : (1 : ℝ) ≤ 1 + w)
  rw [log_mul (by positivity) (by positivity), log_pow]
  push_cast
  linarith only [hloge, hlogv, hlogKv, hlogm, hlogg, hlogw, hv]

end Real

namespace TNLean.MPS.AreaLaw.ALVV

/-- `1 ≤ log (L + 2)` for `L ≥ 2`. -/
theorem one_le_log_add_two {L : ℕ} (hL : 2 ≤ L) : 1 ≤ Real.log ((L : ℝ) + 2) := by
  have h4 : (4 : ℝ) ≤ (L : ℝ) + 2 := by exact_mod_cast (show 4 ≤ L + 2 by omega)
  rw [← Real.log_exp 1]
  exact Real.log_le_log (Real.exp_pos 1)
    ((by linarith only [Real.exp_one_lt_d9] : Real.exp 1 ≤ 4).trans h4)

end TNLean.MPS.AreaLaw.ALVV
