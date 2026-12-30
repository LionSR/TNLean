/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.PVBS.WState.LatticeBound
public import TNLean.MPS.Examples.PVBS.WState.OmissionLower

/-!
# How the optimal W gap approaches the cubic upper bound

Measure the relative deficit from `L³/N²`. It vanishes quadratically in
the omitted fraction. Here we derive the sharp lower coefficient and
quantitative estimates for the upper coefficient. Project results.
-/

@[expose] public section

noncomputable section

open Filter Real
open scoped Topology

namespace MPSTensor.WState

open Dicke

variable {N L n k : ℕ} [NeZero N] [NeZero n] {x y : ℝ}


open ManyBody

local notation "A" => continuumStiffness
local notation "d" => ((N : ℝ) - L)

/-- Relative loss compared to the sharp universal upper bound. -/
def cubicLoss (N L : ℕ) [NeZero N] : ℝ :=
  1 - (N : ℝ) ^ 2 * maximumGap N 1 L / (L : ℝ) ^ 3

theorem cubicLoss_nonneg (hl : 2 ≤ L) (hu : L ≤ N) : 0 ≤ cubicLoss N L := by
  have hp : 0 < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn := Nat.cast_pos (α := ℝ) |>.mpr (NeZero.pos N)
  rw [cubicLoss, sub_nonneg, div_le_one (by positivity)]
  exact (le_div_iff₀' (pow_pos hn 2)).mp (maximumGap_cubic hl hu).2

theorem cubicLoss_le (hl : 2 ≤ L) (hu : L ≤ N) :
    cubicLoss N L ≤ 1 - cubicMinimum := by
  have hp : 0 < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn := Nat.cast_pos (α := ℝ) |>.mpr (NeZero.pos N)
  have h := (maximumGap_cubic hl hu).1
  rw [cubicLoss]
  field_simp at h ⊢
  linarith only [h]

/-- **Quadratic deficit** with the optimal lower coefficient. -/
theorem cubicLoss_lower (hl : 2 ≤ L) (hu : L ≤ N) :
    (1 - A) * (d / N) ^ 2 ≤ cubicLoss N L := by
  have hn := Nat.cast_pos (α := ℝ) |>.mpr (NeZero.pos N)
  have hp : 0 < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have ha : 0 < 1 - A := by linarith only [continuumStiffness_bounds.2]
  have ht := (maximumGap_quadratic_iff.mpr (le_refl (A⁻¹ - 1))) N L hl hu
  have h := continuumStiffness_pos
  field_simp at ht
  have hv : 0 ≤ (N : ℝ) ^ 2 - d ^ 2 :=
    sub_nonneg.mpr (pow_le_pow_left₀ (sub_nonneg.mpr (Nat.cast_le.mpr hu))
      (sub_le_self _ hp.le) _)
  have hz := mul_nonneg (mul_nonneg ha.le hv) (cubicLoss_nonneg hl hu)
  unfold cubicLoss at hz ⊢
  field_simp at hz ⊢
  linarith only [hz, mul_le_mul_of_nonneg_left ht (sq_nonneg (N : ℝ))]

/-- The long-window reward controls the loss in units of the retained
range. This is exact for one omitted site. -/
theorem cubicLoss_long (hl : 2 ≤ L) (hu : L ≤ N) :
    cubicLoss N L ≤ (d / L) ^ 2 := by
  have hn := Nat.cast_pos (α := ℝ) |>.mpr (NeZero.pos N)
  have hp : 0 < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have h := maximumGap_long_lower hu
  unfold longGap at h
  unfold cubicLoss
  field_simp at h ⊢
  linarith only [mul_le_mul_of_nonneg_left h hn.le]

/-- Saving from the nonconstant pair test, keeping its dependence on
the integer omission count. -/
theorem cubicLoss_omission (hL : L < N) (hn : 4 * (N - L) ≤ 3 * L)
    {r : ℝ} (hr : r * d ^ 2 ≤ 2 * meanDeficit d) :
    cubicLoss N L ≤ (1 - r * (25 / 32)) * (d / L) ^ 2 := by
  have h₁ : 4 * d ≤ 3 * L := by rw [← Nat.cast_sub hL.le]; exact_mod_cast hn
  have h₂ : 1 ≤ d := by
    rw [← Nat.cast_sub hL.le]
    exact_mod_cast (show 1 ≤ N - L by omega)
  have hp : 0 < (L : ℝ) := by linarith
  have hN := Nat.cast_pos (α := ℝ) |>.mpr (NeZero.pos N)
  have hh : 25 / 32 * L ≤ N * (1 - (d / N + d / (6 * L))) := by
    field_simp
    linarith only [mul_le_mul_of_nonneg_left h₁ hN.le, mul_le_mul_of_nonneg_left h₁ hp.le]
  have hu := mul_le_mul hr hh (by positivity) (by unfold meanDeficit; nlinarith)
  have hm := maximumGap_omission_lower hL hn
  rw [mul_left_comm (2 * meanDeficit d)] at hu
  have hv := hu.trans (mul_le_mul_of_nonneg_left hm hN.le)
  unfold cubicLoss
  unfold longGap at hv
  field_simp at hv ⊢
  linarith only [hv]

end MPSTensor.WState
