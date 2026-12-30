/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.PVBS.WState.ShapeFactor
public import TNLean.MPS.Examples.PVBS.WState.UniformBounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-!
# Explicit lower bounds on the macroscopic W gap

The uniform sine construction and the long-window omission count
give elementary functions bounding the limit from below. These are
project results.
-/

@[expose] public section

noncomputable section

open Filter Real
open scoped Topology

namespace MPSTensor.WState

open Dicke

variable {N L n k : ℕ} [NeZero N] [NeZero n] {x y : ℝ}


open IntervalDispersion

omit [NeZero N] in
private theorem sinc_weight (hN : 0 < N) (hL : 0 < L) :
    uniformWeight N L =
      sinc (π * ((L : ℝ) / N) / 2) ^ 2 / sinc (π / N / 2) ^ 2 := by
  rw [sinc_of_ne_zero (by positivity), sinc_of_ne_zero (by positivity), uniformWeight,
    mul_div_assoc', mul_comm π, div_mul_eq_mul_div, mul_comm π]
  field_simp

/-- Limit of the sine construction for positive aspect ratio. -/
theorem tendsto_uniformGap_density {ι : Type*} {l : Filter ι} {M R : ι → ℕ}
    (hm : Tendsto M l atTop) (hr : Tendsto R l atTop)
    (ht : Tendsto (fun i ↦ (R i : ℝ) / M i) l (𝓝 x)) :
    Tendsto (fun i ↦ uniformGap (M i) (R i) / M i) l
      (𝓝 (x * (1 - sinc (π * x / 2) ^ 2))) := by
  have hb : Tendsto (fun i ↦ π / M i / 2) l (𝓝 0) := by
    simpa using ((tendsto_natCast_atTop_atTop.comp hm).const_div_atTop π).div_const 2
  have hu := ((continuous_sinc.tendsto _).comp ((ht.const_mul π).div_const 2)).pow 2
  have hv := ((continuous_sinc.tendsto _).comp hb).pow 2
  rw [sinc_zero, one_pow] at hv
  have he := ht.mul (tendsto_const_nhds (x := (1 : ℝ)) |>.sub (hu.div hv one_ne_zero))
  rw [div_one] at he
  refine he.congr' ?_
  filter_upwards [hm.eventually_gt_atTop 0, hr.eventually_gt_atTop 0] with i hi hj
  simp only [Function.comp_apply, Pi.div_apply, uniformGap,
    sinc_weight hi hj, div_mul_eq_mul_div]

/-- **Two elementary lower curves** with no unknown finite-size optima. -/
theorem gapShape_lower (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    max (x * (1 - sinc (π * x / 2) ^ 2)) (x * (2 * x - 1)) ≤ gapShape x := by
  rcases hx.1.eq_or_lt with rfl | h
  · simp
  obtain ⟨M, R, hM, hm, hr, hu, ht⟩ := exists_aspect_sequence ⟨h, hx.2⟩
  have hg := tendsto_gapShape hm (Eventually.of_forall fun i ↦ (hu i).1) ht
  refine max_le (le_of_tendsto_of_tendsto (tendsto_uniformGap_density hm hr ht) hg ?_)
    (le_of_tendsto_of_tendsto (ht.mul ((ht.const_mul 2).sub_const 1)) hg ?_)
  · filter_upwards [hr.eventually (eventually_ge_atTop 2)] with i hi
    exact div_le_div_of_nonneg_right (uniformGap_le_maximumGap hi (hu i).1) (Nat.cast_nonneg _)
  refine Eventually.of_forall fun i ↦ ?_
  simpa only [longGap, Pi.mul_apply, div_mul_eq_mul_div, mul_div_assoc] using
    div_le_div_of_nonneg_right (maximumGap_long_lower (hu i).1) (Nat.cast_nonneg (α := ℝ) (M i))

/-- Uniform cubic lower bound after removal of the lattice correction. -/
theorem gapShape_cubic_lower (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    7 / 10 * x ^ 3 ≤ gapShape x := by
  rcases hx.1.eq_or_lt with rfl | h
  · simp
  obtain ⟨M, R, hM, hm, hr, hu, ht⟩ := exists_aspect_sequence ⟨h, hx.2⟩
  have hg := tendsto_gapShape hm (Eventually.of_forall fun i ↦ (hu i).1) ht
  have hz : Tendsto (fun i ↦ 1 / (R i : ℝ) ^ 2) atTop (𝓝 0) := by
    simpa [inv_pow] using ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hr).inv_tendsto_atTop.pow 2
  have hv := (((tendsto_const_nhds (x := (1 : ℝ))).sub hz).const_mul (7 / 10)).mul (ht.pow 3)
  rw [sub_zero, mul_one] at hv
  refine le_of_tendsto_of_tendsto hv hg ?_
  filter_upwards [hr.eventually (eventually_ge_atTop 2)] with i hi
  have := NeZero.pos (M i)
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right
    (maximumGap_cubic_discrete hi (hu i).1) (Nat.cast_nonneg (α := ℝ) (M i)))
  field_simp

end MPSTensor.WState
