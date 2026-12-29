/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.PVBS.WState.OmissionScaling
public import TNLean.MPS.Examples.PVBS.WState.ShapeFactor

/-!
# The full-range endpoint of the W gap curve

The finite omission estimate implies a one-sided expansion through
second order, with an explicit cubic remainder. This is a project result.
-/

@[expose] public section

noncomputable section

open Filter Real
open scoped Topology

namespace MPSTensor.WState

open Dicke

variable {N L n k : ℕ} [NeZero N] [NeZero n] {x y : ℝ}


open ManyBody

private theorem density_omitted {d : ℕ} (hd : 0 < d) (hn : 4 * d ≤ N) :
    let y := (d : ℝ) / N
    |maximumGap N 1 (N - d) / N - (1 - 3 * y) - (8 * y ^ 2 - 2 * (1 / N : ℝ) ^ 2) / 3| ≤
      10 * y ^ 3 / (3 * (1 - y)) := by
  have hp : 0 < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hq : (d : ℝ) < N := Nat.cast_lt.mpr (by omega)
  have hs := maximumGap_omission_error hd hn
  have hu : meanDeficit d ≤ (d : ℝ) ^ 2 / 3 := by unfold meanDeficit; linarith
  have h := hs.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu
    (show (0 : ℝ) ≤ 10 by norm_num)) (div_nonneg (Nat.cast_nonneg d) (sub_nonneg.mpr hq.le)))
  dsimp only
  apply le_of_mul_le_mul_left _ (pow_pos hp 2)
  rw [← abs_of_pos (pow_pos hp 2), ← abs_mul, abs_of_pos (pow_pos hp 2)]
  refine le_trans (le_of_eq ?_) (h.trans_eq ?_)
  · congr 1
    field_simp
  have := sub_pos.mpr hq
  rw [show 1 - (d : ℝ) / N = ((N : ℝ) - d) / N by rw [sub_div, div_self hp.ne']]
  field_simp

/-- Uniform second-order error near the full-range endpoint. -/
theorem gapShape_omission_error (hy : y ∈ Set.Icc (0 : ℝ) (1 / 4)) :
    |gapShape (1 - y) - (1 - 3 * y) - 8 * y ^ 2 / 3| ≤ 10 * y ^ 3 / (3 * (1 - y)) := by
  rcases hy.1.eq_or_lt with rfl | h
  · norm_num
  obtain ⟨M, R, hM, hm, hr, hu, ht⟩ := exists_aspect_sequence (x := y) ⟨h, by linarith [hy.2]⟩
  have ht' : Tendsto (fun i ↦ ((M i - R i : ℕ) : ℝ) / M i) atTop (𝓝 (1 - y)) := by
    refine (ht.const_sub 1).congr fun i ↦ ?_
    rw [Nat.cast_sub (hu i).1, sub_div, div_self (Nat.cast_ne_zero.mpr (NeZero.ne _))]
  have hg := tendsto_gapShape hm (Eventually.of_forall fun i ↦ Nat.sub_le _ _) ht'
  have hz := (tendsto_natCast_atTop_atTop.comp hm).const_div_atTop (1 : ℝ)
  have hc := (((ht.pow 2).const_mul 8).sub ((hz.pow 2).const_mul 2)).div_const 3
  rw [zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero] at hc
  have ha := ((hg.sub ((ht.const_mul 3).const_sub 1)).sub hc).abs
  have hb := ((ht.pow 3).const_mul 10).div ((ht.const_sub 1).const_mul 3)
    (by linarith [hy.2])
  refine le_of_tendsto_of_tendsto ha hb ?_
  filter_upwards [hr.eventually_gt_atTop 0] with i hi
  have hl := (div_le_iff₀ (Nat.cast_pos.mpr (NeZero.pos _))).mp ((hu i).2.trans hy.2)
  exact density_omitted hi (by exact_mod_cast (show 4 * (R i : ℝ) ≤ M i by linarith))

/-- The quadratic coefficient at full range is `8/3`. -/
theorem tendsto_gapShape_omission :
    Tendsto (fun y ↦ (gapShape (1 - y) - (1 - 3 * y)) / y ^ 2) (𝓝[>] 0) (𝓝 (8 / 3)) := by
  have hu : Tendsto (fun y : ℝ ↦ 10 * y / (3 * (1 - y))) (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun y : ℝ ↦ 10 * y / (3 * (1 - y))) 0 := by
      fun_prop (disch := norm_num)
    simpa using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  refine Metric.tendsto_nhds.mpr fun ε he ↦ ?_
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)), hu.eventually (gt_mem_nhds he)]
    with y (hy : 0 < y) hy' hb
  rw [Real.dist_eq]
  refine lt_of_le_of_lt ?_ hb
  rw [show (gapShape (1 - y) - (1 - 3 * y)) / y ^ 2 - 8 / 3 =
      (gapShape (1 - y) - (1 - 3 * y) - 8 * y ^ 2 / 3) / y ^ 2 by field_simp,
    abs_div, abs_of_pos (pow_pos hy 2), div_le_iff₀ (pow_pos hy 2)]
  exact (gapShape_omission_error ⟨hy.le, hy'⟩).trans_eq (by ring)

end MPSTensor.WState
