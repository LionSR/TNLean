/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.ProjectorFactorization.TimeCone
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Length and amplitude for independent time cones

Project estimates for the setting of Hastings, arXiv:0705.2024v4, lines 96–112,
139–142 and 766–907. At fixed propagation parameters only the amplitude changes
when a larger energy budget is supplied. Choosing a spatial length below the
range costs three times the difference in available distance.
-/

@[expose] public section

noncomputable section

open Real ManyBody

namespace TNLean.MPS.AreaLaw

variable {R : ℕ} {x a v ρ : ℝ}

/-- Length in lattice units for a cone of spatial scale `ρ` and time
rate `v` in gap units. -/
def coneLength (ρ v : ℝ) := 4 * ρ * max 2 v

/-- The distance assigned to the original range windows before dividing
the remaining distance equally between three localization steps. -/
def coneOffset (R : ℕ) (ρ : ℝ) := 3 * ((rangeStep R : ℝ) - ρ)

/-- The error amplitude charges a square root of the localization prefactor
and just one power of the larger dimensionless rate. -/
def coneAmplitude (R : ℕ) (x a v : ℝ) :=
  √(max 1 (a / 3)) * max (chainScale R x) (max 2 v)

/-- Prefactor of the projector approximation in the physical distance.
The arguments `x` and `v` are in gap units. -/
def coneConst (R : ℕ) (x a v ρ : ℝ) :=
  12 * coneAmplitude R x a v * exp (coneOffset R ρ / (6 * coneLength ρ v))

theorem eight_le_coneLength (hρ : 1 ≤ ρ) (v : ℝ) : 8 ≤ coneLength ρ v := by
  have hl := le_max_left (2 : ℝ) v
  exact (by norm_num : (8 : ℝ) ≤ 4 * 1 * 2).trans (by unfold coneLength; gcongr)

theorem coneLength_pos (hρ : 1 ≤ ρ) (v : ℝ) : 0 < coneLength ρ v :=
  lt_of_lt_of_le (by norm_num) (eight_le_coneLength hρ v)

/-- Both the time rate and the energy scale are bounded by the amplitude. -/
theorem max_le_coneAmplitude (R : ℕ) (x a v : ℝ) :
    max (chainScale R x) (max 2 v) ≤ coneAmplitude R x a v :=
  le_mul_of_one_le_left (le_trans (chainScale_pos _ _).le (le_max_left _ _))
    (one_le_sqrt.mpr (le_max_left _ _))

theorem two_le_coneAmplitude (R : ℕ) (x a v : ℝ) :
    2 ≤ coneAmplitude R x a v :=
  (two_le_chainScale R x).trans ((le_max_left _ _).trans (max_le_coneAmplitude R x a v))

/-- A single comparison for both products of energy and propagation scales. -/
theorem coneAmplitude_sq (R : ℕ) (x a v : ℝ) :
    a * max (chainScale R x) (max 2 v) ^ 2 ≤ 3 * coneAmplitude R x a v ^ 2 := by
  rw [coneAmplitude, mul_pow, sq_sqrt (by positivity), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (by linarith only [le_max_right (1 : ℝ) (a / 3)]) (sq_nonneg _)

/-- The physical prefactor dominates the shorter-distance amplitude. -/
theorem one_le_coneConst (R : ℕ) (x a v : ℝ) (hρ : 1 ≤ ρ) (hr : ρ ≤ rangeStep R) :
    1 ≤ coneConst R x a v ρ := by
  have he : 0 ≤ coneOffset R ρ := mul_nonneg (by norm_num) (sub_nonneg.mpr hr)
  have := coneLength_pos hρ v
  exact one_le_mul_of_one_le_of_one_le (by linarith only [two_le_coneAmplitude R x a v])
    (one_le_exp (by positivity))

/-- Write the exponential error using just the remaining distance. -/
theorem coneConst_mul_exp (R : ℕ) (x a v ρ l : ℝ) :
    coneConst R x a v ρ * exp (-(l / (6 * coneLength ρ v))) =
      12 * coneAmplitude R x a v *
        exp (-((l - coneOffset R ρ) / coneLength ρ v) / 6) := by
  rw [coneConst, mul_assoc, ← exp_add]
  ring_nf

/-- At the cut-based parameters the amplitude coincides exactly with the
scale for the unrestricted theorem. -/
theorem coneAmplitude_cut (R : ℕ) (x : ℝ) :
    coneAmplitude R x 3 (chainTimeRate R x) = chainScale R x := by
  simp [coneAmplitude, chainScale]

/-- The moderate-length regime is covered by the zero contraction. -/
theorem one_le_error_of_le_eighteen {s W : ℝ} (hw : 2 ≤ W) (hs : s ≤ 18) :
    1 ≤ 12 * W * exp (-s / 6) := by
  rw [neg_div, exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _), one_mul]
  refine (exp_le_exp.mpr (show s / 6 ≤ 3 by linarith only [hs])).trans ?_
  have he : exp 1 ≤ 2.8 := by linarith only [Real.exp_one_lt_d9]
  rw [show (3 : ℝ) = 1 + 1 + 1 by norm_num, exp_add, exp_add]
  refine (mul_le_mul (mul_le_mul he he (exp_pos _).le (by norm_num))
    he (exp_pos _).le (by norm_num)).trans ?_
  linarith

end TNLean.MPS.AreaLaw
