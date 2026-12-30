/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.PVBS.DickeOmission
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Density dependence of the optimal all-but-one-site gap

At minority fraction `x` the leading coefficient is
`1/(1-x)-3x`. It has a unique minimum strictly below half filling.
The unscaled error is positive and belongs to `[3/4,1]`, uniformly
up to the endpoints. These are project estimates.
-/

@[expose] public section

noncomputable section

open Filter Real
open scoped Topology

namespace MPSTensor.Dicke

variable {N m k : ℕ} {x : ℝ}

/-- Leading energy per site as a function of the minority fraction. -/
def omissionRate (x : ℝ) : ℝ := 1 / (1 - x) - 3 * x

/-- A square remainder identifies both the minimum and the unique
minimizing minority fraction. -/
theorem omissionRate_sub (hx : x < 1) :
    omissionRate x - (2 * √3 - 3) = ((1 - x) * √3 - 1) ^ 2 / (1 - x) := by
  unfold omissionRate
  field_simp
  linear_combination -(1 - x) ^ 2 * Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)

theorem omissionRate_min_iff (hx : x < 1) :
    omissionRate x = 2 * √3 - 3 ↔ x = 1 - √3 / 3 := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  rw [← sub_eq_zero, omissionRate_sub hx, div_eq_zero_iff,
    or_iff_left (sub_pos.mpr hx).ne', sq_eq_zero_iff]
  constructor
  · intro h
    linarith only [congrArg (· * √3) h, congrArg (fun z ↦ (1 - x) * z) hs]
  rintro rfl
  linarith only [hs]

theorem omissionRate_min (hx : x < 1) : 2 * √3 - 3 ≤ omissionRate x := by
  rw [← sub_nonneg, omissionRate_sub hx]
  exact div_nonneg (sq_nonneg _) (sub_pos.mpr hx).le

variable [NeZero N]

private theorem rate_correction (hm : 2 * m ≤ N) :
    N * omissionRate ((m : ℝ) / N) - omitOneGap N m =
      1 - m * ((N : ℝ) - 2 * m) / (((N : ℝ) - m) * (N - (m : ℝ) + 1)) := by
  have hn : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos _)
  have hd : 0 < (N : ℝ) - m := sub_pos.mpr (by
    exact_mod_cast (show m < N by have := NeZero.pos N; omega))
  have ht : 0 < (N : ℝ) - m + 1 := by linarith
  unfold omissionRate omitOneGap omitOneWeight
  field_simp
  ring

/-- Uniform finite-size correction, including polarized states. -/
theorem maximumGap_pred_error (hk : k ≤ N) :
    let m := min k (N - k)
    N * omissionRate ((m : ℝ) / N) - maximumGap N k (N - 1) ∈
      Set.Icc (3 / 4 : ℝ) 1 := by
  intro m
  have hm : 2 * m ≤ N := by unfold m; omega
  have hn : 2 * (m : ℝ) ≤ N := by exact_mod_cast hm
  have hd : 0 < (N : ℝ) - m := sub_pos.mpr (by
    exact_mod_cast (show m < N by have := NeZero.pos N; omega))
  rw [maximumGap_pred hk, rate_correction hm]
  constructor
  · rw [le_sub_comm, div_le_iff₀ (by positivity)]
    linarith only [sq_nonneg ((N : ℝ) - 3 * m), hd]
  exact sub_le_self _ (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hn))
    (by positivity))

/-- A uniform extensive gap in every filling at proper maximal range. -/
theorem maximumGap_pred_lower (hk : k ≤ N) :
    N * (2 * √3 - 3) - 1 ≤ maximumGap N k (N - 1) := by
  have hn : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos _)
  have hm : (min k (N - k) : ℕ) / (N : ℝ) < 1 := (div_lt_one hn).mpr (by
    exact_mod_cast (show min k (N - k) < N by have := NeZero.pos N; omega))
  linarith only [(maximumGap_pred_error hk).2, mul_le_mul_of_nonneg_left
    (omissionRate_min hm) hn.le]

/-- The smallest of the optimized gaps, with the interaction
allowed to depend on the filling. -/
def worstFillingGap (N L : ℕ) [NeZero N] : ℝ :=
  (Finset.range (N + 1)).inf' (Finset.nonempty_range_iff.mpr (by omega))
    (fun k ↦ maximumGap N k L)

theorem worstFillingGap_le (hk : k ≤ N) (L : ℕ) :
    worstFillingGap N L ≤ maximumGap N k L :=
  Finset.inf'_le (fun k ↦ maximumGap N k L) (Finset.mem_range_succ_iff.mpr hk)

theorem worstFillingGap_pred_lower (N : ℕ) [NeZero N] :
    N * (2 * √3 - 3) - 1 ≤ worstFillingGap N (N - 1) :=
  Finset.le_inf' _ _ fun _ hk ↦ maximumGap_pred_lower (Finset.mem_range_succ_iff.mp hk)

variable {ι : Type*} {l : Filter ι} {M K : ι → ℕ} [∀ i, NeZero (M i)]

/-- Thermodynamic limit along any sequence with convergent minority
density. The hypothesis allows particles and holes to exchange roles. -/
theorem tendsto_maximumGap_pred (hM : Tendsto M l atTop) (hk : ∀ᶠ i in l, K i ≤ M i)
    (hx : x < 1)
    (ht : Tendsto (fun i ↦ (min (K i) (M i - K i) : ℕ) / (M i : ℝ)) l (𝓝 x)) :
    Tendsto (fun i ↦ maximumGap (M i) (K i) (M i - 1) / M i) l (𝓝 (omissionRate x)) := by
  let r (i) := omissionRate ((min (K i) (M i - K i) : ℕ) / (M i : ℝ))
  have hr : Tendsto r l (𝓝 (omissionRate x)) :=
    (tendsto_const_nhds.div (tendsto_const_nhds.sub ht) (sub_pos.mpr hx).ne').sub
      (ht.const_mul 3)
  have hb : Tendsto (fun i ↦ r i - 1 / M i) l (𝓝 (omissionRate x)) := by
    simpa using hr.sub ((tendsto_natCast_atTop_atTop.comp hM).const_div_atTop 1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hb hr ?_ ?_
  · filter_upwards [hk] with i hi
    have hp := Nat.cast_pos (α := ℝ) |>.mpr (NeZero.pos (M i))
    rw [le_div_iff₀ hp, sub_mul, div_mul_cancel₀ _ hp.ne']
    rw [mul_comm]
    exact sub_le_comm.mp (maximumGap_pred_error hi).2
  filter_upwards [hk] with i hi
  rw [div_le_iff₀ (Nat.cast_pos.mpr (NeZero.pos (M i)) : (0 : ℝ) < M i)]
  unfold r
  rw [mul_comm]
  linarith only [(maximumGap_pred_error hi).1]

/-- The sharp uniform asymptotic coefficient is §2√3-3§. -/
theorem tendsto_worstFillingGap_pred (hM : Tendsto M l atTop) :
    Tendsto (fun i ↦ worstFillingGap (M i) (M i - 1) / M i) l (𝓝 (2 * √3 - 3)) := by
  let t := 1 - √3 / 3
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hn := Real.sqrt_nonneg 3
  have h₀ : 0 ≤ t := by unfold t; nlinarith
  have h₁ : 2 * t ≤ 1 := by unfold t; nlinarith
  let k (i) := ⌊t * M i⌋₊
  have hk (i) : 2 * k i ≤ M i := by
    have h := Nat.floor_le (mul_nonneg h₀ (Nat.cast_nonneg (α := ℝ) (M i)))
    exact_mod_cast (show 2 * (k i : ℝ) ≤ M i by
      unfold k
      linarith only [h, mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg (α := ℝ) (M i))])
  have ht : Tendsto (fun i ↦ (min (k i) (M i - k i) : ℕ) / (M i : ℝ)) l (𝓝 t) := by
    have he (i) : min (k i) (M i - k i) = k i := by have := hk i; omega
    simp only [he]
    exact (tendsto_nat_floor_mul_div_atTop h₀).comp (tendsto_natCast_atTop_atTop.comp hM)
  have hu := tendsto_maximumGap_pred hM
    (Eventually.of_forall (fun i ↦ show k i ≤ M i by have := hk i; omega)) (by linarith : t < 1) ht
  rw [(omissionRate_min_iff (by linarith : t < 1)).mpr rfl] at hu
  have hb : Tendsto (fun i ↦ 2 * √3 - 3 - 1 / M i) l (𝓝 (2 * √3 - 3)) := by
    simpa using (tendsto_const_nhds (x := 2 * √3 - 3)).sub
      ((tendsto_natCast_atTop_atTop.comp hM).const_div_atTop (1 : ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hb hu (fun i ↦ ?_) fun i ↦ ?_
  · have hp := Nat.cast_pos (α := ℝ) |>.mpr (NeZero.pos (M i))
    change 2 * √3 - 3 - 1 / M i ≤ worstFillingGap (M i) (M i - 1) / M i
    rw [le_div_iff₀ hp, sub_mul, div_mul_cancel₀ _ hp.ne', mul_comm]
    exact worstFillingGap_pred_lower _
  exact div_le_div_of_nonneg_right (worstFillingGap_le
    (show k i ≤ M i by have := hk i; omega) _) (Nat.cast_nonneg _)

end MPSTensor.Dicke
