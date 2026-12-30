/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.PVBS.WState.UpperEstimate
public import TNLean.MPS.Examples.PVBS.WStateBlocking
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Sharp leading term of the optimal W gap

At every sublinear range the complete optimization problem has a
single leading term, with a relative error bounded explicitly in
terms of the aspect ratio. For diverging ranges it gives a universal
coefficient multiplying `L³/N²` and the exact limiting gap at the
critical range. These are project results.
-/

@[expose] public section

noncomputable section

open Filter Real Asymptotics
open scoped Topology

namespace IntervalDispersion

/-- The continuum limit of the positive eigenvalue of the interval
kernel, normalized by the cube of the number of points. -/
theorem tendsto_stiffness :
    Tendsto (fun L : ℕ ↦ stiffness L / L ^ 3) atTop (𝓝 ((1 + 3 / √5) / 24)) := by
  let f (x : ℝ) := ((1 - x) / 12 + √((1 - x) * (3 - 7 * x) / 240)) / 2
  have h : Continuous f := by unfold f; fun_prop
  have hz : f 0 = (1 + 3 / √5) / 24 := by
    have he : √((1 - 0) * (3 - 7 * 0) / 240) = 1 / (4 * √5) := by
      apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
      rw [sq_sqrt (by norm_num), div_pow, mul_pow, sq_sqrt (by norm_num)]
      norm_num
    unfold f
    rw [he]
    ring
  have ht : Tendsto (fun L : ℕ ↦ ((L : ℝ)⁻¹) ^ 2) atTop (𝓝 0) := by
    simpa using (tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop.pow 2
  rw [← hz]
  refine ((h.tendsto _).comp ht).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with L hL
  have hp : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have he : √((1 - ((L : ℝ)⁻¹) ^ 2) * (3 - 7 * ((L : ℝ)⁻¹) ^ 2) / 240) =
      rms L / (L : ℝ) ^ 2 := by
    conv_rhs => rhs; rw [← Real.sqrt_sq (sq_nonneg (L : ℝ))]
    rw [rms, ← sqrt_div (by rw [← rms_sq]; positivity)]
    congr 1
    field_simp
  simp only [Function.comp_apply, f, he, stiffness, variance]
  field_simp

end IntervalDispersion

namespace MPSTensor.WState

open IntervalDispersion Dicke

variable {N L : ℕ} [NeZero N]

/-- Coefficient of `L³/N²` at diverging sublinear range. -/
def continuumStiffness : ℝ := π ^ 2 * ((1 + 3 / √5) / 24)

theorem continuumStiffness_pos : 0 < continuumStiffness := by
  unfold continuumStiffness
  positivity

/-- Uniform finite-size bounds, valid for all ratios. -/
theorem maximumGap_stiffness (hL : 2 ≤ L) (hN : L ≤ N) :
    stiffness L * (π / ((N : ℝ) + 5 * L)) ^ 2 ≤ maximumGap N 1 L ∧
    maximumGap N 1 L ≤ stiffness L * (π / N) ^ 2 *
      (1 + π ^ 2 / 6 * ((L : ℝ) / N) ^ 3) :=
  ⟨maximumGap_lower hL hN, gap_le_stiffness_mul (maximumGap_admits hL hN) hL hN⟩

/-- In the sublinear regime the leading expression itself is an upper bound. -/
theorem maximumGap_ratio (hL : 2 ≤ L) (hN : 16 * L ≤ N) :
    maximumGap N 1 L / (stiffness L * (π / N) ^ 2) ∈
      Set.Icc ((1 / (1 + 5 * ((L : ℝ) / N))) ^ 2) 1 := by
  have hn := (Nat.cast_pos (α := ℝ)).mpr (NeZero.pos N)
  have hp := stiffness_pos hL
  refine ⟨(le_div_iff₀ (by positivity)).mpr ?_, (div_le_one (by positivity)).mpr
    (gap_le_stiffness (maximumGap_admits hL (by omega)) hL hN)⟩
  refine le_trans (le_of_eq ?_) (maximumGap_lower hL (by omega))
  field_simp

variable {ι : Type*} {l : Filter ι} {M R : ι → ℕ} [∀ i, NeZero (M i)]

/-- Sharp equivalent valid even when the range oscillates with size. -/
theorem maximumGap_isEquivalent (hL : ∀ᶠ i in l, 2 ≤ R i)
    (ht : Tendsto (fun i ↦ (R i : ℝ) / M i) l (𝓝 0)) :
    (fun i ↦ maximumGap (M i) 1 (R i)) ~[l]
      (fun i ↦ stiffness (R i) * (π / M i) ^ 2) := by
  refine (isEquivalent_iff_tendsto_one ?_).mpr ?_
  · filter_upwards [hL] with i hi
    have := stiffness_pos hi
    have := (Nat.cast_pos (α := ℝ)).mpr (NeZero.pos (M i))
    positivity
  have hv : ∀ᶠ i in l, 16 * R i ≤ M i := by
    filter_upwards [ht.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 16))] with i hi
    have hn := (Nat.cast_pos (α := ℝ)).mpr (NeZero.pos (M i))
    have hb := (div_le_iff₀ hn).mp hi
    exact_mod_cast (show 16 * (R i : ℝ) ≤ M i by linarith)
  have hb : Tendsto (fun i ↦ (1 / (1 + 5 * ((R i : ℝ) / M i))) ^ 2) l (𝓝 1) := by
    simpa using (((ht.const_mul 5).const_add 1).inv₀ (by norm_num)).pow 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hb tendsto_const_nhds ?_ ?_
  · filter_upwards [hL, hv] with i hi hv using (maximumGap_ratio hi hv).1
  filter_upwards [hL, hv] with i hi hv using (maximumGap_ratio hi hv).2

/-- Sharp coefficient at each fixed interaction length. -/
theorem tendsto_maximumGap_fixed (hL : 2 ≤ L) (hm : Tendsto M l atTop) :
    Tendsto (fun i ↦ (M i : ℝ) ^ 2 * maximumGap (M i) 1 L) l
      (𝓝 (π ^ 2 * stiffness L)) := by
  have ht := maximumGap_isEquivalent (Eventually.of_forall (fun _ ↦ hL))
    ((tendsto_natCast_atTop_atTop.comp hm).const_div_atTop (L : ℝ))
  have hs := stiffness_pos hL
  have he := (isEquivalent_iff_tendsto_one (by
    filter_upwards with i
    have := (Nat.cast_pos (α := ℝ)).mpr (NeZero.pos (M i))
    positivity)).mp ht
  rw [← mul_one (π ^ 2 * stiffness L)]
  refine (he.const_mul _).congr' (Eventually.of_forall fun i ↦ ?_)
  simp only [Pi.div_apply]
  have := (Nat.cast_pos (α := ℝ)).mpr (NeZero.pos (M i))
  field_simp

/-- Universal constant for diverging sublinear range. -/
theorem tendsto_maximumGap_cubic (hr : Tendsto R l atTop)
    (ht : Tendsto (fun i ↦ (R i : ℝ) / M i) l (𝓝 0)) :
    Tendsto (fun i ↦ (M i : ℝ) ^ 2 * maximumGap (M i) 1 (R i) / (R i : ℝ) ^ 3) l
      (𝓝 (π ^ 2 * ((1 + 3 / √5) / 24))) := by
  have hL := hr.eventually (eventually_ge_atTop 2)
  have he := (isEquivalent_iff_tendsto_one (by
    filter_upwards [hL] with i hi
    have := stiffness_pos hi
    have := (Nat.cast_pos (α := ℝ)).mpr (NeZero.pos (M i))
    positivity)).mp (maximumGap_isEquivalent hL ht)
  have hb := (he.mul (tendsto_stiffness.comp hr)).const_mul (π ^ 2)
  rw [one_mul] at hb
  refine hb.congr' ?_
  · filter_upwards [hL] with i hi
    simp only [Function.comp_apply, Pi.div_apply]
    have := stiffness_pos hi
    have := (Nat.cast_pos (α := ℝ)).mpr (NeZero.pos (M i))
    field_simp

/-- Exact limiting gap throughout the critical window, including
a vanishing scaled range. -/
theorem tendsto_maximumGap_critical {c : ℝ} (hr : Tendsto R l atTop)
    (hc : Tendsto (fun i ↦ (R i : ℝ) ^ 3 / (M i : ℝ) ^ 2) l (𝓝 c)) :
    Tendsto (fun i ↦ maximumGap (M i) 1 (R i)) l
      (𝓝 (π ^ 2 * ((1 + 3 / √5) / 24) * c)) := by
  have hL := hr.eventually (eventually_ge_atTop 2)
  have ht : Tendsto (fun i ↦ (R i : ℝ) / M i) l (𝓝 0) := by
    have hu := (hc.div_atTop (tendsto_natCast_atTop_atTop.comp hr)).sqrt
    rw [sqrt_zero] at hu
    refine hu.congr' ?_
    filter_upwards [hL] with i hi
    have hp : 0 < (R i : ℝ) := by exact_mod_cast (by omega : 0 < R i)
    have := (Nat.cast_pos (α := ℝ)).mpr (NeZero.pos (M i))
    rw [Function.comp_apply, show (R i : ℝ) ^ 3 / (M i : ℝ) ^ 2 / R i =
      ((R i : ℝ) / M i) ^ 2 by field_simp, Real.sqrt_sq (by positivity)]
  refine ((tendsto_maximumGap_cubic hr ht).mul hc).congr' ?_
  filter_upwards [hL] with i hi
  have hp : 0 < (R i : ℝ) := by exact_mod_cast (by omega : 0 < R i)
  have := (Nat.cast_pos (α := ℝ)).mpr (NeZero.pos (M i))
  field_simp

end MPSTensor.WState
