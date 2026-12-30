/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# The pressure of a one-dimensional Fermi gas with quadratic dispersion

We normalize momentum so that the kinetic energy is `(π t)² / 2`. The
fugacity `z` is nonnegative. The pressure is Lipschitz in `z` with the
optimal constant `1 / √(2π)` and has a global quadratic remainder at zero.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace Real

variable {x y z w : ℝ}

/-- The grand-canonical pressure integral in one dimension. -/
def fermiPressure (z : ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), log (1 + z * exp (-((π * t) ^ 2 / 2)))

/-- Simple Lipschitz estimate on the nonnegative half-line. -/
theorem abs_log_one_add_sub_le (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |log (1 + x) - log (1 + y)| ≤ |x - y| := by
  wlog h : y ≤ x generalizing x y
  · rw [abs_sub_comm, abs_sub_comm x]
    exact this hy hx (le_of_not_ge h)
  rw [abs_of_nonneg (sub_nonneg.mpr (log_le_log (by positivity)
    (add_le_add_right h 1))), abs_of_nonneg (sub_nonneg.mpr h),
    ← log_div (by positivity) (by positivity)]
  refine (log_le_sub_one_of_pos (by positivity)).trans ?_
  rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
  nlinarith only [mul_nonneg (sub_nonneg.mpr h) hy]

/-- The leading dilute term has a global quadratic remainder. -/
theorem sub_log_one_add_bounds (hx : 0 ≤ x) :
    0 ≤ x - log (1 + x) ∧ x - log (1 + x) ≤ x ^ 2 := by
  refine ⟨by linarith only [log_le_sub_one_of_pos (by positivity : 0 < 1 + x)], ?_⟩
  have h := one_sub_inv_le_log_of_pos (by positivity : 0 < 1 + x)
  have h' : x - x ^ 2 ≤ 1 - (1 + x)⁻¹ := by
    rw [le_sub_comm, inv_le_iff_one_le_mul₀ (by positivity)]
    nlinarith only [pow_nonneg hx 3]
  linarith only [h', h]

private theorem exp_eq_gaussian (t : ℝ) :
    exp (-((π * t) ^ 2 / 2)) = exp (-(π ^ 2 / 2) * t ^ 2) := by congr 1; ring

private theorem gaussian_half_line :
    ∫ t in Ioi (0 : ℝ), exp (-((π * t) ^ 2 / 2)) = 1 / √(2 * π) := by
  simp_rw [exp_eq_gaussian, integral_gaussian_Ioi]
  rw [show π / (π ^ 2 / 2) = 2 ^ 2 / (2 * π) by field_simp,
    sqrt_div (by norm_num), sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  ring

theorem integrable_fermiPressure (hz : 0 ≤ z) :
    Integrable (fun t : ℝ ↦ log (1 + z * exp (-((π * t) ^ 2 / 2)))) := by
  apply ((integrable_exp_neg_mul_sq (show 0 < π ^ 2 / 2 by positivity)).const_mul z).mono'
  · exact (Continuous.log (by fun_prop) (fun _ ↦ by positivity)).aestronglyMeasurable
  refine Filter.Eventually.of_forall fun t ↦ ?_
  simp only [norm_eq_abs, abs_of_nonneg (log_nonneg
    (le_add_of_nonneg_right (by positivity : 0 ≤ z * exp (-((π * t) ^ 2 / 2)))))]
  rw [exp_eq_gaussian]
  exact sub_nonneg.mp (sub_log_one_add_bounds (by positivity)).1

/-- A sharp Lipschitz estimate in fugacity. -/
theorem abs_fermiPressure_sub_le (hz : 0 ≤ z) (hw : 0 ≤ w) :
    |fermiPressure z - fermiPressure w| ≤ |z - w| / √(2 * π) := by
  unfold fermiPressure
  rw [← integral_sub (integrable_fermiPressure hz).integrableOn
    (integrable_fermiPressure hw).integrableOn]
  have hg : Integrable (fun t : ℝ ↦ exp (-((π * t) ^ 2 / 2))) := by
    simp_rw [exp_eq_gaussian]
    exact integrable_exp_neg_mul_sq (by positivity)
  refine abs_integral_le_integral_abs.trans ?_
  rw [div_eq_mul_one_div _ (√(2 * π)), ← gaussian_half_line, ← integral_const_mul]
  apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
    (hg.const_mul _).integrableOn
  refine Filter.Eventually.of_forall fun t ↦
    (abs_log_one_add_sub_le (by positivity) (by positivity)).trans_eq ?_
  rw [← sub_mul, abs_mul, abs_of_pos (exp_pos _)]

/-- The classical gas approximation, with a quadratic error valid
even at unit fugacity. -/
theorem fermiPressure_dilute_bounds (hz : 0 ≤ z) :
    0 ≤ z / √(2 * π) - fermiPressure z ∧
      z / √(2 * π) - fermiPressure z ≤ z ^ 2 / (2 * √π) := by
  have hg : Integrable (fun t : ℝ ↦ exp (-((π * t) ^ 2 / 2))) := by
    simp_rw [exp_eq_gaussian]
    exact integrable_exp_neg_mul_sq (by positivity)
  have h₂ : z ^ 2 / (2 * √π) = ∫ t in Ioi (0 : ℝ), z ^ 2 * exp (-(π ^ 2) * t ^ 2) := by
    rw [integral_const_mul, integral_gaussian_Ioi, show π / π ^ 2 = 1 / π by field_simp,
      sqrt_div (by norm_num), sqrt_one]
    ring
  unfold fermiPressure
  rw [div_eq_mul_one_div z, ← gaussian_half_line, ← integral_const_mul,
    ← integral_sub (hg.const_mul z).integrableOn (integrable_fermiPressure hz).integrableOn, h₂]
  constructor
  · exact setIntegral_nonneg measurableSet_Ioi fun t _ ↦ (sub_log_one_add_bounds (by positivity)).1
  apply setIntegral_mono_on
    ((hg.const_mul z).sub (integrable_fermiPressure hz)).integrableOn
    ((integrable_exp_neg_mul_sq (by positivity : 0 < π ^ 2)).const_mul _).integrableOn
    measurableSet_Ioi
  intro t _
  refine (sub_log_one_add_bounds (by positivity)).2.trans_eq ?_
  rw [mul_pow, sq (exp _), ← exp_add]
  congr 2
  ring

/-- Pressure per unit fugacity, extended to the Maxwell–Boltzmann
limit at zero. -/
def fermiPressureRatio (z : ℝ) : ℝ :=
  if z = 0 then 1 / √(2 * π) else fermiPressure z / z

open Filter
open scoped Topology

/-- Continuity from positive activities, including the dilute endpoint. -/
theorem tendsto_fermiPressureRatio {ι : Type*} {l : Filter ι} {u : ι → ℝ}
    (hu : ∀ i, 0 < u i) (hz : 0 ≤ z) (h : Tendsto u l (𝓝 z)) :
    Tendsto (fun i ↦ fermiPressure (u i) / u i) l (𝓝 (fermiPressureRatio z)) := by
  unfold fermiPressureRatio
  split
  next he =>
    subst z
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) ?_ (show
      Tendsto (fun i ↦ u i / (2 * √π)) l (𝓝 0) by simpa using h.div_const (2 * √π))
    intro i
    have hi := hu i
    have hb := fermiPressure_dilute_bounds hi.le
    rw [norm_eq_abs, abs_sub_comm, show 1 / √(2 * π) = (u i / √(2 * π)) / u i by
        field_simp, div_sub_div_same, abs_div, abs_of_pos hi, abs_of_nonneg hb.1]
    exact (div_le_div_of_nonneg_right hb.2 hi.le).trans_eq (by field_simp)
  next he =>
    refine Tendsto.div ?_ h he
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have ht : Tendsto (fun i ↦ |u i - z| / √(2 * π)) l (𝓝 0) := by
      simpa using (h.sub_const z).abs.div_const (√(2 * π))
    exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun i ↦
      by simpa only [norm_eq_abs] using abs_fermiPressure_sub_le (hu i).le hz) ht

end Real
