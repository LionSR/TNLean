/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Entropy.Relative.EffectRelativeEntropy
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# A logarithmic lower bound from a quadratic test probability

For a test accepted with probability at least `(1-2t)²` in one state and at
most `12t²` in the other, binary relative entropy gives a gain of
`2 log(1/t) - 4`. There is no error proportional to the length. Project
estimate for Hastings, arXiv:0705.2024v4, eqs. `LU` and `relent`, lines 470–503.
-/

@[expose] public section

open Real

namespace TNLean.MPS.AreaLaw.Hastings

/-- Entropy of a binary outcome costs at most `log 2`. -/
theorem binaryRelativeEntropy_ge_log {a b : ℝ} (ha : 1 / 2 ≤ a) (ha' : a < 1)
    (hb : 0 < b) (hb' : b < 1) :
    a * (-log b) - log 2 ≤ binaryRelativeEntropy a b := by
  have ha₀ : 0 < a := by linarith
  have h₀ := binaryRelativeEntropy_le_of_le (b := 1 / 2) (a := 1 / 2)
    (by norm_num) (by norm_num) le_rfl ha ha'.le
  have h₁ := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ha'.le)
    (log_nonpos (sub_nonneg.mpr hb'.le) (sub_le_self _ hb.le))
  have hn : 1 - a ≠ 0 := (sub_pos.mpr ha').ne'
  have he : 1 - (1 : ℝ) / 2 = 1 / 2 := by norm_num
  unfold binaryRelativeEntropy at h₀ ⊢
  rw [he, div_self (by norm_num : (1 : ℝ) / 2 ≠ 0), log_one, log_div ha₀.ne' (by norm_num),
    log_div hn (by norm_num), one_div, log_inv] at h₀
  rw [log_div ha₀.ne' hb.ne', log_div hn (sub_pos.mpr hb').ne']
  linarith only [h₀, h₁]

private theorem log24 : log 24 ≤ 16 / 5 := by
  rw [log_le_iff_le_exp (by norm_num), show (16 : ℝ) / 5 = 3 * 1 + 1 / 5 by norm_num,
    exp_add, show exp (3 * 1) = exp 1 ^ 3 by rw [← exp_natCast_mul]; norm_num]
  exact le_trans (by norm_num : (24 : ℝ) ≤ 2.718 ^ 3 * (1 / 5 + 1))
    (mul_le_mul (pow_le_pow_left₀ (by norm_num) (by linarith only [exp_one_gt_d9]) 3)
      (add_one_le_exp _) (by norm_num) (by positivity))

private theorem log_ratio : log (25 / 3) ≤ 11 / 5 := by
  rw [log_le_iff_le_exp (by norm_num), show (11 : ℝ) / 5 = 2 * 1 + 1 / 5 by norm_num,
    exp_add, show exp (2 * 1) = exp 1 ^ 2 by rw [← exp_natCast_mul]; norm_num]
  exact le_trans (by norm_num : (25 : ℝ) / 3 ≤ 2.7 ^ 2 * (1 / 5 + 1))
    (mul_le_mul (pow_le_pow_left₀ (by norm_num) (by linarith only [exp_one_gt_d9]) 2)
      (add_one_le_exp _) (by norm_num) (by positivity))

private theorem probability_loss_le {t : ℝ} (ht : 0 < t) (hs : t ≤ 1 / 7) :
    (1 - (1 - 2 * t) ^ 2) * (-log (12 * t ^ 2)) ≤ 4 / 5 := by
  have h := log_le_sub_one_of_pos (by positivity : 0 < (10 * t)⁻¹)
  have he : -log (12 * t ^ 2) = log (25 / 3) + 2 * log (10 * t)⁻¹ := by
    rw [← log_inv, show (12 * t ^ 2)⁻¹ = 25 / 3 * ((10 * t)⁻¹) ^ 2 by field_simp; ring,
      log_mul (by norm_num) (by positivity), log_pow]
    norm_num
  have h₁ : -log (12 * t ^ 2) ≤ 1 / 5 + 2 * (10 * t)⁻¹ := by
    linarith only [he, h, log_ratio]
  refine (mul_le_mul_of_nonneg_left h₁ (by nlinarith : 0 ≤ 1 - (1 - 2 * t) ^ 2)).trans ?_
  rw [show (1 - (1 - 2 * t) ^ 2) * (1 / 5 + 2 * (10 * t)⁻¹) = 4 / 5 * (1 - t ^ 2) by
    field_simp; ring]
  nlinarith only [sq_nonneg t]

/-- **Quadratic test.** A nonnegative information bound which dominates
the binary test at small error gains twice the negative log of the error,
up to four nats. -/
theorem log_gain_of_quadratic_test {t I : ℝ} (ht : 0 < t) (hI : 0 ≤ I)
    (hsmall : t ≤ 1 / 7 → binaryRelativeEntropy ((1 - 2 * t) ^ 2) (12 * t ^ 2) ≤ I) :
    -(2 * log t) - 4 ≤ I := by
  rcases le_or_gt t (1 / 7) with hs | hs
  · have hb : 12 * t ^ 2 < 1 := by nlinarith
    have ha : 1 / 2 ≤ (1 - 2 * t) ^ 2 := by
      nlinarith only [hs, sq_nonneg (t - 1 / 7)]
    have he := (binaryRelativeEntropy_ge_log ha (by nlinarith) (by positivity) hb).trans
      (hsmall hs)
    have h := probability_loss_le ht hs
    have hlog : log 2 + log 12 ≤ 16 / 5 := by
      rw [← log_mul (by norm_num) (by norm_num), show (2 : ℝ) * 12 = 24 by norm_num]
      exact log24
    rw [log_mul (by norm_num) (by positivity), log_pow] at he h
    push_cast at he h
    linarith only [he, h, hlog]
  · have h : log t⁻¹ ≤ 2 := by
      rw [log_le_iff_le_exp (by positivity), show exp 2 = exp 1 ^ 2 by
        rw [← exp_natCast_mul]; norm_num]
      exact le_trans (by rw [inv_le_iff_one_le_mul₀ ht]; linarith : t⁻¹ ≤ 7)
        (by nlinarith only [exp_one_gt_d9])
    rw [log_inv] at h
    linarith only [h, hI]

end TNLean.MPS.AreaLaw.Hastings
