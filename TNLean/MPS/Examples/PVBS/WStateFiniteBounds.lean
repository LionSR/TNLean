/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.PVBS.WStateOptimalGap
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.SeriesBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Finite-size advantage over the best uniform field

On two, three and four sites the optimum has a rational closed form.
At every size the advantage over the open-chain gap is positive and
bounded by `π⁴/(2 N⁵)`. We keep the coefficient sharp by estimating
the shift through the boundary equation and the concavity of sine.
-/

@[expose] public section

noncomputable section

open Real

namespace MPSTensor.WState

theorem optimalGap_two : optimalGap 2 = 2 := by
  have h : IsOptimalAngle 2 π := by
    constructor
    · norm_num [Set.mem_Icc]
      linarith [pi_pos]
    norm_num [quantization]
  rw [optimalGap, ← (isOptimalAngle_iff (by decide : 2 ≤ 2)).mp h, cos_pi]
  norm_num

theorem optimalGap_three : optimalGap 3 = 2 / 3 := by
  let x := optimalAngle 3
  have h : IsOptimalAngle 3 x := optimalAngle_spec (by decide)
  have hc : 0 < cos (x / 2) := by
    have he := h.1
    norm_num [Set.mem_Icc] at he
    apply cos_pos_of_mem_Ioo
    constructor <;> linarith [pi_pos]
  have he := h.2
  norm_num only [quantization, Nat.cast_ofNat] at he
  rw [show (1 / 2 : ℝ) * x = x / 2 by ring] at he
  have hs := cos_add_cos (3 / 2 * x) (x / 2)
  rw [show (3 / 2 * x + x / 2) / 2 = x by ring,
    show (3 / 2 * x - x / 2) / 2 = x / 2 by ring] at hs
  change 1 - cos x = 2 / 3
  exact mul_right_cancel₀ hc.ne' (by linarith)

theorem optimalGap_four : optimalGap 4 = 1 / 3 := by
  let x := optimalAngle 4
  have h : IsOptimalAngle 4 x := optimalAngle_spec (by decide)
  have hc : 0 < 1 + cos x := by
    have he := h.1
    norm_num [Set.mem_Icc] at he
    have hp : 0 < cos x := cos_pos_of_mem_Ioo (by constructor <;> linarith [pi_pos])
    linarith
  have he := h.2
  norm_num [quantization, cos_two_mul] at he
  change 1 - cos x = 1 / 3
  exact mul_right_cancel₀ hc.ne' (by linarith)

variable {N : ℕ}

local notation "θ" => optimalAngle N
local notation "Δ" => optimalGap N
local notation "η" => pvbsOpenGap (1 : ℂ) N

/-- Excess of the half-circumference phase over a right angle. -/
def shift (N : ℕ) : ℝ := ((N : ℝ) * optimalAngle N - π) / 2

theorem optimalAngle_pos (hN : 2 ≤ N) : 0 < θ :=
  lt_trans (by positivity) ((optimalAngle_spec hN).lt hN)

theorem shift_bounds (hN : 2 ≤ N) : 0 < shift N ∧ shift N ≤ θ / 2 := by
  have hn : 1 < (N : ℝ) := by exact_mod_cast (show 1 < N from hN)
  have h := (optimalAngle_spec hN).1.2
  have h' := (div_lt_iff₀ (by linarith : (0 : ℝ) < N)).mp ((optimalAngle_spec hN).lt hN)
  rw [le_div_iff₀ (by linarith : (0 : ℝ) < N - 1)] at h
  unfold shift
  constructor <;> linarith

theorem shift_eq (hN : 2 ≤ N) : sin (shift N) = Δ / 2 * sin (θ - shift N) := by
  have h := (optimalAngle_spec hN).2
  unfold quantization at h
  rw [show N / 2 * θ = π / 2 - -shift N by unfold shift; ring,
    show (N / 2 - 1) * θ = π / 2 - (θ - shift N) by unfold shift; ring,
    cos_pi_div_two_sub, sin_neg, cos_pi_div_two_sub] at h
  unfold optimalGap
  linarith

theorem angle_sub (hN : 2 ≤ N) : θ - π / N = 2 * (shift N / N) := by
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  unfold shift
  field_simp

theorem advantage_eq (hN : 2 ≤ N) :
    Δ - η = 2 * sin (θ - shift N / N) * sin (shift N / N) := by
  have he := angle_sub hN
  rw [optimalGap, pvbsOpenGap_one, sub_sub_sub_cancel_left, cos_sub_cos,
    show (π / N + θ) / 2 = θ - shift N / N by linarith,
    show (π / N - θ) / 2 = -(shift N / N) by linarith, sin_neg]
  ring

private theorem sin_ratio {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ π) :
    a * sin b ≤ b * sin a := by
  have hp := ha.trans_le hab
  have h := strictConcaveOn_sin_Icc.concaveOn.2 ⟨le_rfl, pi_pos.le⟩ ⟨hp.le, hb⟩
    (sub_nonneg.mpr ((div_le_one hp).mpr hab)) (div_nonneg ha.le hp.le)
  simp only [smul_eq_mul, sin_zero, mul_zero, zero_add, div_mul_cancel₀ _ hp.ne'] at h
  rw [div_mul_eq_mul_div, div_le_iff₀ hp, mul_comm (sin a)] at h
  exact h (sub_add_cancel _ _)

/-- Sine concavity on the interval between the two phase arguments. -/
theorem shift_mul_le (hN : 2 ≤ N) : shift N * (2 + Δ) ≤ θ * Δ := by
  obtain ⟨hp, hu⟩ := shift_bounds hN
  have hx := (optimalAngle_spec hN).1.2.trans (endpoint_le_pi hN)
  have hs : 0 < sin (θ - shift N) :=
    sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have he := sin_ratio hp (show shift N ≤ θ - shift N by linarith) (by linarith)
  rw [shift_eq hN] at he
  exact le_of_mul_le_mul_right (by linarith) hs

theorem shift_le_cube (hN : 2 ≤ N) : shift N ≤ θ ^ 3 / 4 := by
  have hd := optimalGap_pos hN
  have hp := (shift_bounds hN).1
  have hr : Δ ≤ θ ^ 2 / 2 := by unfold optimalGap; linarith [one_sub_sq_div_two_le_cos (x := θ)]
  linarith [shift_mul_le hN, mul_pos hd hp, mul_le_mul_of_nonneg_left hr (optimalAngle_pos hN).le]

private theorem tangent_four {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x ^ 4 - 4 * x ^ 3 * (x - y) ≤ y ^ 4 := by
  linarith only [mul_nonneg (sq_nonneg (x - y))
    (show 0 ≤ 3 * x ^ 2 + 2 * x * y + y ^ 2 by positivity)]

private theorem sin_tangent {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) :
    sin x ≤ x * (1 - 3 * (1 - cos x) / 10) := by
  have h : x ^ 5 ≤ x ^ 3 := pow_le_pow_of_le_one hx hu (by decide)
  linarith [sin_le_sub_cube_add_pow_five hx,
    mul_le_mul_of_nonneg_left (one_sub_sq_div_two_le_cos (x := x)) hx, pow_nonneg hx 3]

private theorem angle_bound (hN : 5 ≤ N) :
    θ ^ 4 * (2 - 3 * Δ / 5) ≤ (π / N) ^ 4 * (2 + Δ) := by
  have hn : 5 ≤ (N : ℝ) := by exact_mod_cast hN
  have h₂ : 2 ≤ N := by omega
  have hx := (optimalAngle_pos h₂).le
  have hd := (optimalGap_pos h₂).le
  have h : (θ - π / N) * (2 + Δ) ≤ 2 / 5 * θ * Δ := by
    rw [angle_sub h₂, mul_div_assoc', div_mul_eq_mul_div, div_le_iff₀ (by linarith : (0 : ℝ) < N)]
    linarith [shift_mul_le h₂, mul_le_mul_of_nonneg_left hn (mul_nonneg hx hd)]
  linarith only [mul_le_mul_of_nonneg_left h (pow_nonneg hx 3),
    mul_le_mul_of_nonneg_right (tangent_four hx (by positivity : 0 ≤ π / N))
      (by positivity : 0 ≤ 2 + Δ)]

private theorem advantage_large (hN : 5 ≤ N) : (N : ℝ) ^ 5 * (Δ - η) ≤ π ^ 4 / 2 := by
  have h₂ : 2 ≤ N := by omega
  have hn : 5 ≤ (N : ℝ) := by exact_mod_cast hN
  have hx := (optimalAngle_pos h₂).le
  have hd := (optimalGap_pos h₂).le
  have ht := (shift_bounds h₂).1.le
  have hu : θ ≤ 1 :=
    (optimalAngle_spec h₂).1.2.trans ((div_le_one (by linarith : (0 : ℝ) < N - 1)).mpr
      (by linarith [pi_lt_four]))
  have hs : 0 ≤ sin θ := sin_nonneg_of_nonneg_of_le_pi hx (by linarith [pi_gt_three])
  have hy : shift N / N ≤ θ := by
    linarith [div_le_self ht (by linarith : (1 : ℝ) ≤ N), (shift_bounds h₂).2]
  have hv : 0 ≤ sin (shift N / N) :=
    sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [pi_gt_three])
  have he : N * (Δ - η) ≤ 2 * sin θ * shift N := by
    rw [advantage_eq h₂]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left
      (sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) (by linarith [pi_gt_three])
      (sub_le_self θ (by positivity : 0 ≤ shift N / N))) (by norm_num : (0 : ℝ) ≤ 2))
      (sin_le (by positivity : 0 ≤ shift N / N)) hv (by positivity))
      (Nat.cast_nonneg N)).trans_eq ?_
    field_simp
  have hr : Δ ≤ θ ^ 2 / 2 := by unfold optimalGap; linarith [one_sub_sq_div_two_le_cos (x := θ)]
  have hc : (N : ℝ) * (Δ - η) ≤ (π / N) ^ 4 / 2 := by
    apply le_of_mul_le_mul_right _ (show 0 < 2 + Δ by positivity)
    have hf : sin θ ≤ θ * (1 - 3 * Δ / 10) := sin_tangent hx hu
    calc
      _ ≤ 2 * sin θ * shift N * (2 + Δ) := mul_le_mul_of_nonneg_right he (by positivity)
      _ ≤ 2 * sin θ * (θ * Δ) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (shift_mul_le h₂) (by positivity)
      _ ≤ θ ^ 3 * sin θ := by linarith [mul_le_mul_of_nonneg_left hr (mul_nonneg hx hs)]
      _ ≤ θ ^ 4 * (2 - 3 * Δ / 5) / 2 := by
        linarith [mul_le_mul_of_nonneg_left hf (pow_nonneg hx 3)]
      _ ≤ _ := by linarith [angle_bound hN]
  rw [div_pow] at hc
  have hn' : 0 < (N : ℝ) := by linarith
  field_simp at hc
  linarith

/-- **Sharp finite upper bound on the improvement.** Its leading
constant cannot be decreased even on an arbitrary tail of lengths. -/
theorem advantage_upper (hN : 2 ≤ N) : (N : ℝ) ^ 5 * (Δ - η) ≤ π ^ 4 / 2 := by
  by_cases h : 5 ≤ N
  · exact advantage_large h
  have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3.14) pi_gt_d2.le 4
  rw [pvbsOpenGap_one]
  interval_cases N
  · norm_num [optimalGap_two]
    linarith
  · norm_num [optimalGap_three, cos_pi_div_three]
    linarith
  have hs : √2 ≤ 1.415 := by nlinarith [sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  norm_num [optimalGap_four, cos_pi_div_four]
  linarith

end MPSTensor.WState
