/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.Algebra.FermiIntegral
import TNLean.Algebra.CycleDirichlet
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Uniform quadratic-band approximation for fermions

After a change of scale by `b`, the cosine band has the same pressure as
a quadratic band up to `π⁴ √π z / (48 b²)`. The estimate retains the
fugacity factor even as `z` tends to zero.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace Real

variable {t z b x y : ℝ}

private theorem exp_sub_rate (h : x ≤ y) :
    |exp (-x) - exp (-y)| ≤ (y - x) * exp (-x) := by
  rw [abs_of_nonneg (sub_nonneg.mpr (exp_le_exp.mpr (neg_le_neg h)))]
  have he := mul_le_mul_of_nonneg_right (add_one_le_exp (x - y)) (exp_pos (-x)).le
  rw [← exp_add, show x - y + -x = -y by ring] at he
  linarith only [he]

private theorem gauss₁ (t : ℝ) : t ^ 2 * exp (-(2 * t ^ 2)) ≤ exp (-t ^ 2) := by
  apply (mul_le_mul_of_nonneg_right (le_trans (le_add_of_nonneg_right zero_le_one)
    (add_one_le_exp (t ^ 2))) (exp_pos _).le).trans_eq
  rw [← exp_add]
  congr 1
  ring

private theorem gauss₂ (t : ℝ) : t ^ 4 * exp (-(2 * t ^ 2)) ≤ exp (-t ^ 2) := by
  have h : t ^ 2 ≤ exp (t ^ 2 / 2) := by
    linarith only [two_mul_le_exp (x := t ^ 2 / 2)]
  have hs := mul_self_le_mul_self (sq_nonneg _) h
  rw [← exp_add, show t ^ 2 / 2 + t ^ 2 / 2 = t ^ 2 by ring, ← pow_add] at hs
  apply (mul_le_mul_of_nonneg_right hs (exp_pos _).le).trans_eq
  rw [← exp_add]
  congr 1
  ring

private theorem band_internal (hz : 0 ≤ z) (hb : 0 < b) (ht : 0 ≤ t) (htb : t ≤ b) :
    b ^ 2 * |log (1 + z * exp (-(b ^ 2 * (1 - cos (π * t / b))))) -
      log (1 + z * exp (-((π * t) ^ 2 / 2)))| ≤
        π ^ 4 / 24 * z * exp (-t ^ 2) := by
  let x := b ^ 2 * (1 - cos (π * t / b))
  let y := (π * t) ^ 2 / 2
  have hlow : 2 * t ^ 2 ≤ x := by
    have ha : |π * t / b| ≤ π := by
      rw [abs_of_nonneg (by positivity), div_le_iff₀ hb]
      exact mul_le_mul_of_nonneg_left htb pi_pos.le
    calc
      _ = b ^ 2 * (2 / π ^ 2 * (π * t / b) ^ 2) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (by linarith only [cos_le_one_sub_mul_cos_sq ha]) (sq_nonneg b)
  have h := one_sub_cos_scaled_error (π * t) hb
  have hu : b ^ 2 * (y - x) ≤ π ^ 4 / 24 * t ^ 4 :=
    (mul_le_mul_of_nonneg_left h.2 (sq_nonneg b)).trans_eq (by field_simp)
  have he : exp (-x) ≤ exp (-(2 * t ^ 2)) := exp_le_exp.mpr (neg_le_neg hlow)
  calc
    _ ≤ b ^ 2 * |z * exp (-x) - z * exp (-y)| := mul_le_mul_of_nonneg_left
      (abs_log_one_add_sub_le (by positivity) (by positivity)) (sq_nonneg _)
    _ = b ^ 2 * (z * |exp (-x) - exp (-y)|) := by rw [← mul_sub, abs_mul, abs_of_nonneg hz]
    _ ≤ b ^ 2 * (z * ((y - x) * exp (-x))) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (exp_sub_rate (sub_nonneg.mp h.1)) hz) (sq_nonneg _)
    _ = z * (b ^ 2 * (y - x) * exp (-x)) := by ring
    _ ≤ z * (π ^ 4 / 24 * t ^ 4 * exp (-(2 * t ^ 2))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hu he (exp_pos _).le (by positivity)) hz
    _ = π ^ 4 / 24 * z * (t ^ 4 * exp (-(2 * t ^ 2))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (gauss₂ t) (by positivity)

private theorem band_tail (hz : 0 ≤ z) (hb : 0 < b) (ht : b ≤ t) :
    b ^ 2 * |0 - log (1 + z * exp (-((π * t) ^ 2 / 2)))| ≤
      π ^ 4 / 24 * z * exp (-t ^ 2) := by
  have hp : 2 * t ^ 2 ≤ (π * t) ^ 2 / 2 := by
    rw [mul_pow]
    nlinarith only [mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ zero_le_two (by linarith [pi_gt_three] : 2 ≤ π) 2) (sq_nonneg t)]
  have hc : 1 ≤ π ^ 4 / 24 := by
    linarith only [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) pi_gt_three.le 4]
  rw [zero_sub, abs_neg, abs_of_nonneg (log_nonneg (le_add_of_nonneg_right (by positivity)))]
  calc
    _ ≤ t ^ 2 * (z * exp (-(2 * t ^ 2))) := by
      apply mul_le_mul (pow_le_pow_left₀ hb.le ht _) _ (log_nonneg
        (le_add_of_nonneg_right (by positivity))) (sq_nonneg _)
      exact (sub_nonneg.mp (sub_log_one_add_bounds (by positivity)).1).trans
        (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg hp)) hz)
    _ = 1 * z * (t ^ 2 * exp (-(2 * t ^ 2))) := by ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right hc hz) (gauss₁ t)
      (by positivity) (by positivity)

/-- **Cosine-to-quadratic crossover.** Uniform in nonnegative fugacity,
with an absolute error proportional to `z`. -/
theorem fermiPressure_cosine_error (hz : 0 ≤ z) (hb : 0 < b) :
    b ^ 2 * |b * (∫ t : ℝ in 0..1, log (1 + z * exp (-(b ^ 2 * (1 - cos (π * t)))))) -
      fermiPressure z| ≤ π ^ 4 * √π / 48 * z := by
  let f (t : ℝ) := log (1 + z * exp (-(b ^ 2 * (1 - cos (π * t)))))
  let g := (Ioc (0 : ℝ) b).indicator (fun t ↦ f (t / b))
  have hi : (∫ t in Ioi (0 : ℝ), g t) = b * ∫ t in (0 : ℝ)..1, f t := by
    unfold g
    rw [setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr Ioc_subset_Ioi_self,
      ← intervalIntegral.integral_of_le hb.le, intervalIntegral.integral_comp_div f hb.ne',
      zero_div, div_self hb.ne', smul_eq_mul]
  have hg : Integrable g := by
    have hc : Continuous (fun t ↦ f (t / b)) :=
      Continuous.log (by fun_prop) (fun _ ↦ by positivity)
    exact (integrable_indicator_iff measurableSet_Ioc).mpr
      (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
  have he : π ^ 4 * √π / 48 * z = ∫ t in Ioi (0 : ℝ),
      π ^ 4 / 24 * z * exp (-t ^ 2) := by
    simp_rw [show ∀ t : ℝ, -t ^ 2 = -1 * t ^ 2 by intro t; ring, integral_const_mul,
      integral_gaussian_Ioi, div_one]
    ring
  rw [← hi, fermiPressure, ← integral_sub hg.integrableOn
    (integrable_fermiPressure hz).integrableOn, he]
  refine (mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (sq_nonneg b)).trans ?_
  rw [← integral_const_mul]
  have hgi : Integrable (fun t : ℝ ↦ π ^ 4 / 24 * z * exp (-t ^ 2)) := by
    simpa using (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)).const_mul (π ^ 4 / 24 * z)
  apply integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun t ↦ mul_nonneg (sq_nonneg b) (abs_nonneg _)) hgi.integrableOn
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with t ht
  by_cases h : t ≤ b
  · rw [show g t = f (t / b) from indicator_of_mem (show t ∈ Ioc 0 b from ⟨ht, h⟩) _]
    simpa only [f, mul_div_assoc] using band_internal hz hb (le_of_lt ht) h
  · rw [show g t = 0 from indicator_of_notMem (show t ∉ Ioc 0 b from fun e ↦ h e.2) _]
    exact band_tail hz hb (le_of_not_ge h)

end Real
