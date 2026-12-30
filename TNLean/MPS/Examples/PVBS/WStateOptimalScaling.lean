/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.PVBS.WStateFiniteBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.SeriesBounds

/-!
# Scaling of the optimal nearest-neighbour W gap

The advantage over the optimal field is `π⁴/(2N⁵)` with a uniform,
one-sided error of order `N⁻⁷`. Separating out the free dispersion
also gives the first three nonzero terms of the optimum itself.
-/

@[expose] public section

noncomputable section

open Real Filter
open scoped Topology

namespace MPSTensor.WState

variable {N : ℕ}

local notation "θ" => optimalAngle N
local notation "Δ" => optimalGap N
local notation "η" => pvbsOpenGap (1 : ℂ) N
local notation "t" => shift N

/-- A controlled cubic approximation to the phase shift. -/
theorem shift_error (hN : 2 ≤ N) :
    0 ≤ θ ^ 3 / 4 - t ∧ θ ^ 3 / 4 - t ≤ θ ^ 5 / 8 := by
  have hx := (optimalAngle_pos hN).le
  have hd := (optimalGap_pos hN).le
  have hp := (shift_bounds hN).1.le
  have hu := (shift_bounds hN).2
  have he : θ ^ 2 / 2 - Δ ≤ θ ^ 4 / 24 := by
    unfold optimalGap
    linarith [cos_le_one_sub_sq_div_two_add_pow_four θ]
  have hδ : Δ ≤ θ ^ 2 / 2 := by
    unfold optimalGap
    linarith [one_sub_sq_div_two_le_cos (x := θ)]
  have hs : θ - sin (θ - t) ≤ θ ^ 3 / 4 + θ ^ 3 / 6 := by
    linarith [sin_ge_sub_cube (by linarith : 0 ≤ θ - t), shift_le_cube hN,
      pow_le_pow_left₀ (by linarith : 0 ≤ θ - t) (sub_le_self _ hp) 3]
  refine ⟨sub_nonneg.mpr (shift_le_cube hN), ?_⟩
  calc
    _ ≤ θ ^ 3 / 4 - sin t := sub_le_sub_left (sin_le hp) _
    _ = θ / 2 * (θ ^ 2 / 2 - Δ) + Δ / 2 * (θ - sin (θ - t)) := by
      rw [shift_eq hN]
      ring
    _ ≤ θ / 2 * (θ ^ 4 / 24) + (θ ^ 2 / 2) / 2 * (θ ^ 3 / 4 + θ ^ 3 / 6) := by
      exact add_le_add (mul_le_mul_of_nonneg_left he (by positivity))
        ((mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ Δ / 2)).trans
          (mul_le_mul_of_nonneg_right (by linarith) (by positivity)))
    _ = _ := by ring

private theorem sin_product_error {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hπ : y ≤ π) :
    x * y - sin x * sin y ≤ x * y * (x + y) ^ 2 / 6 := by
  have ha := mul_le_mul_of_nonneg_right (sin_ge_sub_cube hx)
    (sin_nonneg_of_nonneg_of_le_pi hy hπ)
  have hb := mul_le_mul_of_nonneg_left (sin_le hy) (show 0 ≤ x ^ 3 by positivity)
  have hc := mul_le_mul_of_nonneg_left (sin_ge_sub_cube hy) hx
  linarith only [ha, hb, hc, sq_nonneg (x * y)]

private theorem unscaled_error (hN : 2 ≤ N) :
    θ ^ 4 / 2 - N * (Δ - η) ≤ (1 / 3 + 1 / (8 * N : ℝ)) * θ ^ 6 := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hx := (optimalAngle_pos hN).le
  have ht := (shift_bounds hN).1.le
  have hu := shift_le_cube hN
  have hy : t / N ≤ θ := by
    have hw : 1 ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
    linarith [div_le_self ht hw, (shift_bounds hN).2]
  have hz : 0 ≤ t / N := by positivity
  have he := sin_product_error (sub_nonneg.mpr hy) hz
    (hy.trans ((optimalAngle_spec hN).1.2.trans (endpoint_le_pi hN)))
  rw [sub_add_cancel] at he
  have hi := mul_le_mul_of_nonneg_left he (show 0 ≤ 2 * (N : ℝ) by positivity)
  have hj : θ ^ 4 / 2 - N * (Δ - η) ≤
      2 * θ * (θ ^ 3 / 4 - t) + 2 * t ^ 2 / N + t * θ ^ 3 / 3 := by
    rw [advantage_eq hN]
    have hk : 0 ≤ t ^ 2 / N * θ ^ 2 := by positivity
    have hi' : 2 * ((θ - t / N) * t - N * (sin (θ - t / N) * sin (t / N))) ≤
        (θ - t / N) * t * θ ^ 2 / 3 := by
      convert hi using 1 <;> field_simp; ring
    linear_combination hi' + hk / 3
  refine hj.trans ?_
  have ha := mul_le_mul_of_nonneg_left (shift_error hN).2 (show 0 ≤ 2 * θ by positivity)
  have hb := div_le_div_of_nonneg_right (pow_le_pow_left₀ ht hu 2) hn.le
  have hc := mul_le_mul_of_nonneg_right hu (show 0 ≤ θ ^ 3 by positivity)
  have hd : (1 / (8 * N : ℝ)) * θ ^ 6 = 2 * ((θ ^ 3 / 4) ^ 2 / N) := by field_simp; ring
  rw [add_mul, hd]
  linear_combination ha + 2 * hb + hc / 3

/-- **Two-sided error of order `N⁻⁷`.** Multiplication by `N⁵` leaves
a nonnegative remainder with an explicit inverse-square bound. -/
theorem advantage_error (hN : 2 ≤ N) :
    0 ≤ π ^ 4 / 2 - (N : ℝ) ^ 5 * (Δ - η) ∧
      π ^ 4 / 2 - (N : ℝ) ^ 5 * (Δ - η) ≤
        (1 / 3 + 1 / (8 * N : ℝ)) * (N : ℝ) ^ 4 * (π / (N - 1 : ℝ)) ^ 6 := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hx := (optimalAngle_pos hN).le
  have hp : π ≤ (N : ℝ) * θ := by linarith [show 0 < ((N : ℝ) * θ - π) / 2 from
    (shift_bounds hN).1]
  refine ⟨sub_nonneg.mpr (advantage_upper hN), ?_⟩
  have he := mul_le_mul_of_nonneg_left (unscaled_error hN)
    (show 0 ≤ (N : ℝ) ^ 4 by positivity)
  have hu := pow_le_pow_left₀ hx (optimalAngle_spec hN).1.2 6
  linarith only [he, pow_le_pow_left₀ pi_pos.le hp 4,
    mul_le_mul_of_nonneg_left hu (by positivity :
      0 ≤ (1 / 3 + 1 / (8 * N : ℝ)) * (N : ℝ) ^ 4)]

/-- The sharp coefficient of the inverse-fifth-power advantage. -/
theorem tendsto_advantage :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 5 * (optimalGap n - pvbsOpenGap 1 n))
      atTop (𝓝 (π ^ 4 / 2)) := by
  have hn := (tendsto_natCast_atTop_atTop (R := ℝ))
  have hx := hn.const_div_atTop 1
  have hh : Tendsto (fun n : ℕ ↦ 1 / 3 + 1 / (8 * n : ℝ)) atTop (𝓝 (1 / 3)) := by
    convert (hx.div_const 8).const_add ((1 : ℝ) / 3) using 2
    · simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    ring
  have ht : Tendsto (fun n : ℕ ↦ (n : ℝ) / (n - 1 : ℝ)) atTop (𝓝 1) := by
    have h := tendsto_const_nhds (x := (1 : ℝ)) |>.div (hx.const_sub 1) (by norm_num)
    rw [sub_zero, div_one] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 1] with n hn'
    have he : 1 < (n : ℝ) := by exact_mod_cast hn'
    have hne : (n : ℝ) - 1 ≠ 0 := by linarith
    simp only [Pi.div_apply]
    field_simp
  have hz := (hh.mul (ht.pow 6)).mul ((hx.pow 2).mul_const (π ^ 6))
  have he := (eventually_ge_atTop 2).mono fun n h ↦ advantage_error h
  have hu : Tendsto (fun n : ℕ ↦ (1 / 3 + 1 / (8 * n : ℝ)) *
      (n : ℝ) ^ 4 * (π / (n - 1 : ℝ)) ^ 6) atTop (𝓝 0) := by
    norm_num at hz
    refine hz.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn'
    have hd : 1 < (n : ℝ) := by exact_mod_cast (show 1 < n from hn')
    have hh' : (n : ℝ) ≠ 0 := by linarith
    have hd' : (n : ℝ) - 1 ≠ 0 := by linarith
    field_simp
  have h := squeeze_zero' (he.mono fun _ h ↦ h.1) (he.mono fun _ h ↦ h.2) hu
  convert h.const_sub (π ^ 4 / 2) using 2 <;> ring

private theorem openGap_remainder (hN : 2 ≤ N) :
    0 ≤ η - ((π / N) ^ 2 / 2 - (π / N) ^ 4 / 24) ∧
      η - ((π / N) ^ 2 / 2 - (π / N) ^ 4 / 24) ≤ (π / N) ^ 6 / 720 := by
  rw [pvbsOpenGap_one]
  have h := Real.sum_lt_cos (show (π / N) ≠ 0 by positivity) (by decide : Even 4) (by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  constructor <;> linarith [cos_le_one_sub_sq_div_two_add_pow_four (π / N)]

/-- **Three-term asymptotics of the optimum.** The first two terms
agree with the free open-chain gap. The next is the leading effect of
the adjacent-pair repulsion. -/
theorem tendsto_optimalGap_correction :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 5 * (optimalGap n -
      ((π / n) ^ 2 / 2 - (π / n) ^ 4 / 24))) atTop (𝓝 (π ^ 4 / 2)) := by
  have hz : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 5 * ((π / n) ^ 6 / 720)) atTop (𝓝 0) := by
    refine ((tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop (π ^ 6 / 720)).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have he : 0 < (n : ℝ) := by exact_mod_cast hn
    field_simp
  have h := (eventually_ge_atTop 2).mono fun n hn ↦ openGap_remainder hn
  have he := squeeze_zero'
    (h.mono fun n hr ↦ mul_nonneg (show 0 ≤ (n : ℝ) ^ 5 by positivity) hr.1)
    (h.mono fun n hr ↦ mul_le_mul_of_nonneg_left hr.2 (show 0 ≤ (n : ℝ) ^ 5 by positivity)) hz
  convert tendsto_advantage.add he using 2
  · ring
  simp

/-- The asymptotically optimal constant over all nearest-neighbour
interactions in the centred norm budget. -/
theorem tendsto_sq_mul_optimalGap :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * optimalGap n) atTop (𝓝 (π ^ 2 / 2)) := by
  have hf : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * pvbsOpenGap 1 n) atTop (𝓝 (π ^ 2 / 2)) := by
    simp only [pvbsOpenGap_one]
    exact tendsto_sq_mul_one_sub_cos_div (x := fun _ ↦ π) tendsto_const_nhds
  have he := tendsto_advantage.div_atTop
    ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_pow₀ (by decide : 3 ≠ 0))
  rw [← add_zero (π ^ 2 / 2)]
  refine (hf.add he).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have h : 0 < (n : ℝ) := by exact_mod_cast hn
  field_simp
  ring

end MPSTensor.WState
