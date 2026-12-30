/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.PVBS.WState.ContactTest
public import TNLean.MPS.Examples.PVBS.WStateFiniteBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.SeriesBounds

/-!
# The worst normalized nearest-neighbour W gap

The smallest value of `N² Δ_N / 8` occurs at exactly eighteen sites.
We use an analytic bound on the tail and a short natural-number
recurrence for the remaining rings. These are project results.
-/

@[expose] public section

noncomputable section

open Real

namespace MPSTensor.WState

variable {N i a b : ℕ}

/-- Sharp uniform lower coefficient for the cubic scaling law. -/
def cubicMinimum : ℝ := (18 : ℝ) ^ 2 * optimalGap 18 / 8

/-- A rational enclosure of the sharp coefficient. -/
theorem cubicMinimum_bounds : cubicMinimum ∈
    Set.Ioo (61631204448 / 100000000000 : ℝ) (61631204449 / 100000000000) := by
  have hlo : 2 * ((4 * 61631204448 : ℕ) : ℝ) <
      ((18 ^ 2 * 100000000000 : ℕ) : ℝ) * optimalGap 18 := by
    rw [lt_optimalGap_iff_transfer (by decide) (by decide)]
    decide +kernel
  have hhi : ¬2 * ((4 * 61631204449 : ℕ) : ℝ) ≤
      ((18 ^ 2 * 100000000000 : ℕ) : ℝ) * optimalGap 18 := by
    rw [le_optimalGap_iff_transfer (by decide) (by decide)]
    decide +kernel
  push_cast at hlo hhi
  unfold cubicMinimum
  constructor <;> linarith

private theorem small_transfer : ∀ i : Fin 32, 3 ≤ i.val → i.val ≠ 18 →
    let a := 4 * 6163121
    let b := i.val ^ 2 * 10000000
    let v := contactTransfer a b (i.val - 3)
    b * v.1 + 3 * a * v.2 < 2 * b * v.2 := by
  decide +kernel

private theorem optimalGap_small (hn : 3 ≤ N) (hs : N < 32) (he : N ≠ 18) :
    6163121 / 10000000 < (N : ℝ) ^ 2 * optimalGap N / 8 := by
  have h : 2 * ((4 * 6163121 : ℕ) : ℝ) < ((N ^ 2 * 10000000 : ℕ) : ℝ) * optimalGap N := by
    have : 0 < N := by omega
    rw [lt_optimalGap_iff_transfer hn (by positivity)]
    exact small_transfer ⟨N, hs⟩ hn he
  push_cast at h
  linarith

private theorem optimalGap_large (hn : 32 ≤ N) :
    6163121 / 10000000 < (N : ℝ) ^ 2 * optimalGap N / 8 := by
  have hN : 32 ≤ (N : ℝ) := by exact_mod_cast hn
  have hp : 0 < (N : ℝ) := by linarith
  have he := openGap_lt_optimalGap (by omega : 2 ≤ N)
  rw [pvbsOpenGap_one] at he
  have hc : π ^ 2 / 16 - π ^ 4 / (192 * (N : ℝ) ^ 2) < (N : ℝ) ^ 2 * optimalGap N / 8 := by
    have h : (π / N) ^ 2 / 2 - (π / N) ^ 4 / 24 < optimalGap N := by
      linarith only [he, cos_le_one_sub_sq_div_two_add_pow_four (π / N)]
    field_simp at h ⊢
    linarith only [h]
  refine lt_trans ?_ hc
  refine lt_of_lt_of_le (b := 3.141592 ^ 2 / 16 - 3.141593 ^ 4 / (192 * 32 ^ 2))
    (by norm_num) ?_
  gcongr
  · exact pi_gt_d6.le
  exact pi_lt_d6.le

/-- A strict separating threshold for every size except eighteen. -/
theorem optimalGap_separation (hn : 2 ≤ N) (he : N ≠ 18) :
    6163121 / 10000000 < (N : ℝ) ^ 2 * optimalGap N / 8 := by
  rcases hn.eq_or_lt with h | h
  · subst N
    norm_num [optimalGap_two]
  exact (lt_or_ge N 32).elim (fun hs ↦ optimalGap_small h hs he) optimalGap_large

/-- The optimal constant and the unique finite ring attaining it. -/
theorem cubicMinimum_le_optimalGap (hn : 2 ≤ N) :
    cubicMinimum ≤ (N : ℝ) ^ 2 * optimalGap N / 8 ∧
      ((N : ℝ) ^ 2 * optimalGap N / 8 = cubicMinimum ↔ N = 18) := by
  by_cases h : N = 18
  · subst N
    norm_num [cubicMinimum]
  have hu := lt_trans (lt_trans cubicMinimum_bounds.2 (by norm_num :
    (61631204449 : ℝ) / 100000000000 < 6163121 / 10000000)) (optimalGap_separation hn h)
  exact ⟨hu.le, iff_of_false hu.ne' h⟩

end MPSTensor.WState
