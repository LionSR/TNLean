/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.ChebyshevAGSP.PhysicalRobustness
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Uniform bounds for the initial AKLV width

The scalar estimates are independent of the existence of a fitting physical
window. They apply to every universal coefficient at least one and provide
the scale comparisons needed by the accuracy-dependent rank argument.

Source: AKLV, arXiv:1301.1162v1, lines 1016--1024 and 1503--1517.
-/

@[expose] public section

open Real

namespace TNLean.MPS.AreaLaw

/-- A conservative universal coefficient for the initial logarithmic rank. -/
noncomputable def aklvInitialRankLogCoefficient (A : ℝ) : ℝ :=
  100 * (A + 1) * (8 + 2 * log (A + 1))

/-- For `s ≥ 1`, `log (q (s² + 1)) ≤ log q + 1 + 2 log s`. -/
private theorem log_width_base_le {q s : ℝ} (hq : 0 < q) (hs : 1 ≤ s) :
    log (q * (s ^ 2 + 1)) ≤ log q + 1 + 2 * log s := by
  have hs0 : 0 < s := by linarith only [hs]
  have h : q * (s ^ 2 + 1) ≤ q * (2 * s ^ 2) :=
    mul_le_mul_of_nonneg_left (by nlinarith only [hs]) hq.le
  refine (log_le_log (by positivity) h).trans ?_
  rw [log_mul hq.ne' (by positivity), log_mul two_ne_zero (by positivity), log_pow]
  push_cast
  linarith only [log_two_lt_d9]

/-- The bounds common to both choices of the initial width: for `v ≥ 1 + log q` and
`s₀ = ⌈A v² / g⌉`, the width dominates `1 / g` and the threshold, is at most `(A + 1) v² / g`, and
has logarithmic rank cost at most `96 (A + 1) v² / g` times a bound of `log (q (s₀² + 1))`.
AKLV, arXiv:1301.1162v1, lines 1016--1024 and 1503--1517. -/
private theorem aklv_initial_width_core {A g v : ℝ} (hA : 1 ≤ A) (hg : 0 < g) (hg1 : g ≤ 1)
    {q : ℕ} (hq : 1 ≤ q) (hv : 1 + log (q : ℝ) ≤ v) :
    let s0 : ℕ := ⌈A * v ^ 2 / g⌉₊
    1 ≤ s0 ∧ 1 / g ≤ (s0 : ℝ) ∧ aklvLogarithmicThreshold g ≤ 1040 * (s0 : ℝ) ∧
      (s0 : ℝ) ≤ (A + 1) * v ^ 2 / g ∧
      log (((q * (s0 ^ 2 + 1)) ^ (32 * (2 * s0 + 1)) : ℕ) : ℝ) ≤
        96 * ((A + 1) * v ^ 2 / g) * (2 * log (A + 1) + 5 * v + 2 * log (1 / g)) := by
  intro s0
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hv1 : 1 ≤ v := by linarith only [hv, log_nonneg hqR]
  have hv0 : 0 < v := one_pos.trans_le hv1
  have hv2 : 1 ≤ v ^ 2 := one_le_pow₀ hv1
  have hgap : 1 / g ≤ (s0 : ℝ) :=
    (div_le_div_of_nonneg_right (one_le_mul_of_one_le_of_one_le hA hv2) hg.le).trans (Nat.le_ceil _)
  have hs1 : (1 : ℝ) ≤ s0 := ((one_le_div hg).mpr hg1).trans hgap
  have hs0 : (0 : ℝ) < s0 := one_pos.trans_le hs1
  have hupper : (s0 : ℝ) ≤ (A + 1) * v ^ 2 / g := by
    have hceil := Nat.ceil_lt_add_one (show 0 ≤ A * v ^ 2 / g by positivity)
    have hvs : 1 ≤ v ^ 2 / g := (one_le_div hg).mpr (hg1.trans hv2)
    refine hceil.le.trans ((add_le_add_right hvs _).trans_eq (by ring))
  refine ⟨by exact_mod_cast hs1, hgap, ?_, hupper, ?_⟩
  · refine (aklvLogarithmicThreshold_le_div hg hg1).trans ?_
    linarith only [hgap, hs0, show 1024 / g = 1024 * (1 / g) by ring]
  have hlogS : log (s0 : ℝ) ≤ log (A + 1) + 2 * (v - 1) + log (1 / g) := by
    have h := log_le_log hs0 hupper
    rw [log_div (by positivity) hg.ne', log_mul (by positivity) (by positivity), log_pow] at h
    push_cast at h
    rw [one_div, log_inv]
    linarith only [h, log_le_sub_one_of_pos hv0]
  have hbase := log_width_base_le (one_pos.trans_le hqR) hs1
  have hbase0 : 0 ≤ log ((q : ℝ) * ((s0 : ℝ) ^ 2 + 1)) :=
    log_nonneg (one_le_mul_of_one_le_of_one_le hqR (by linarith only [sq_nonneg (s0 : ℝ)]))
  rw [Nat.cast_pow, log_pow]
  push_cast
  refine mul_le_mul ?_ (by linarith only [hbase, hlogS, hv, hv1]) hbase0 (by positivity)
  linarith only [hupper, hs1]

/-- Initial-width bounds hold without a chain length or a fitting-window
premise. In particular they supply every auxiliary scale premise in the
sharp accuracy-dependent degree comparison. -/
theorem aklv_initial_width_bounds {A g : ℝ} (hA : 1 ≤ A) (hg : 0 < g) (hg1 : g ≤ 1)
    (q : ℕ) (hq : 1 ≤ q) :
    let u := 1 + log (q : ℝ) + log (1 / g)
    let s0 : ℕ := ⌈A * u ^ 2 / g⌉₊
    1 ≤ u ∧ 1 ≤ s0 ∧ 1 / g ≤ (s0 : ℝ) ∧ log (1 / g) ≤ (s0 : ℝ) ∧
      aklvLogarithmicThreshold g ≤ 1040 * (s0 : ℝ) ∧
      (s0 : ℝ) ≤ (A + 1) * u ^ 2 / g ∧
      log (((q * (s0 ^ 2 + 1)) ^ (32 * (2 * s0 + 1)) : ℕ) : ℝ) ≤
        aklvInitialRankLogCoefficient A / g * u ^ 3 := by
  intro u s0
  have hqlog : 0 ≤ log (q : ℝ) := log_nonneg (by exact_mod_cast hq)
  have hglog : 0 ≤ log (1 / g) := log_nonneg ((one_le_div hg).mpr hg1)
  have hu : 1 + log (q : ℝ) + log (1 / g) = u := rfl
  have hu1 : 1 ≤ u := by linarith only [hu, hqlog, hglog]
  obtain ⟨hs1, hgap, hT, hupper, hD⟩ :=
    aklv_initial_width_core hA hg hg1 hq (show 1 + log (q : ℝ) ≤ u by linarith only [hu, hglog])
  refine ⟨hu1, hs1, hgap, ?_, hT, hupper, hD.trans ?_⟩
  · linarith only [hgap, log_le_sub_one_of_pos (one_div_pos.mpr hg)]
  have hAlog : 0 ≤ log (A + 1) := log_nonneg (by linarith only [hA])
  calc
    _ ≤ 96 * ((A + 1) * u ^ 2 / g) * ((8 + 2 * log (A + 1)) * u) := by
      gcongr
      nlinarith only [hu, hqlog, mul_nonneg hAlog (sub_nonneg.mpr hu1), hu1]
    _ = 96 * (A + 1) * (8 + 2 * log (A + 1)) / g * u ^ 3 := by ring
    _ ≤ aklvInitialRankLogCoefficient A / g * u ^ 3 := by
      unfold aklvInitialRankLogCoefficient
      gcongr
      norm_num

/-- If the initial width is chosen using only `1 + log q`, its logarithmic
rank cost then separates into the printed cubic local-dimension term and one
additional gap logarithm. This is a scalar rank estimate suggested by the
display preceding AKLV, arXiv:1301.1162v1, Theorem 4.3. It does not assert
that this smaller width satisfies the AGSP shrinking--rank tradeoff. -/
theorem aklv_initial_width_separated_bounds {A g : ℝ}
    (hA : 1 ≤ A) (hg : 0 < g) (hg1 : g ≤ 1) (q : ℕ) (hq : 1 ≤ q) :
    let v := 1 + log (q : ℝ)
    let w := log (1 / g)
    let s0 : ℕ := ⌈A * v ^ 2 / g⌉₊
    1 ≤ v ∧ 0 ≤ w ∧ 1 ≤ s0 ∧ 1 / g ≤ (s0 : ℝ) ∧
      aklvLogarithmicThreshold g ≤ 1040 * (s0 : ℝ) ∧
      (s0 : ℝ) ≤ (A + 1) * v ^ 2 / g ∧
      log (((q * (s0 ^ 2 + 1)) ^ (32 * (2 * s0 + 1)) : ℕ) : ℝ) ≤
        aklvInitialRankLogCoefficient A / g * (v ^ 3 + v ^ 2 * w) := by
  intro v w s0
  have hqlog : 0 ≤ log (q : ℝ) := log_nonneg (by exact_mod_cast hq)
  have hw : 0 ≤ w := log_nonneg ((one_le_div hg).mpr hg1)
  have hv : 1 ≤ v := le_add_of_nonneg_right hqlog
  obtain ⟨hs1, hgap, hT, hupper, hD⟩ := aklv_initial_width_core hA hg hg1 hq (le_refl v)
  refine ⟨hv, hw, hs1, hgap, hT, hupper, hD.trans ?_⟩
  have hAlog : 0 ≤ log (A + 1) := log_nonneg (by linarith only [hA])
  calc
    _ ≤ 96 * ((A + 1) * v ^ 2 / g) * ((8 + 2 * log (A + 1)) * (v + w)) := by
      gcongr
      change _ + 2 * w ≤ _
      nlinarith only [mul_nonneg hAlog (sub_nonneg.mpr hv), mul_nonneg hAlog hw, hv, hw]
    _ = 96 * (A + 1) * (8 + 2 * log (A + 1)) / g * (v ^ 3 + v ^ 2 * w) := by ring
    _ ≤ aklvInitialRankLogCoefficient A / g * (v ^ 3 + v ^ 2 * w) := by
      unfold aklvInitialRankLogCoefficient
      gcongr
      norm_num

end TNLean.MPS.AreaLaw
