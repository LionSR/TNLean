/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.PVBS.WState.ShapeBounds
public import TNLean.MPS.Examples.PVBS.WState.CubicMaximum

/-!
# The two optimal coefficients of the W gap interpolation

The stiffness term anchors the estimate at full range. A quadratic
and a mixed term in the omitted length extend it to shorter ranges.
The two coefficients are simultaneously maximal, already for the
limiting shape. The short-range limit fixes one coefficient and the
full-range slope fixes the other. These are project results.
-/

@[expose] public section

noncomputable section

open Filter Real
open scoped Topology

namespace MPSTensor.WState

open Dicke

variable {N L n k : ℕ} [NeZero N] [NeZero n] {x y : ℝ}


local notation "A" => continuumStiffness

/-- Upper bound with two free coefficients and the exact window stiffness. -/
def GapInterpolation (a b : ℝ) : Prop :=
  ∀ (N : ℕ) [NeZero N] (L : ℕ), 2 ≤ L → L ≤ N →
    let d := (N : ℝ) - L
    maximumGap N 1 L * (windowStiffness L + 2 * b * L * d + a * d ^ 2) ≤
      L * windowStiffness L

/-- Corresponding assertion in the thermodynamic limit. -/
def ShapeInterpolation (a b : ℝ) : Prop :=
  ∀ x ∈ Set.Icc (0 : ℝ) 1,
    gapShape x * (A * x ^ 2 + 2 * b * x * (1 - x) + a * (1 - x) ^ 2) ≤ A * x ^ 3

variable {a b : ℝ}

theorem gapInterpolation_of_le (ha : a ≤ 1) (hb : b ≤ A) : GapInterpolation a b := by
  intro N hN L hl hu d
  have hd : 0 ≤ d := sub_nonneg.mpr (Nat.cast_le.mpr hu)
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (maximumGap_nonneg _ _ _))
    (maximumGap_interpolation hl hu).1
  unfold gapDenominator
  exact add_le_add (add_le_add le_rfl (by gcongr)) (mul_le_of_le_one_left (sq_nonneg d) ha)

private theorem GapInterpolation.density (h : GapInterpolation a b)
    (hl : 2 ≤ L) (hu : L ≤ N) :
    let x := (L : ℝ) / N
    maximumGap N 1 L / N * (A * x ^ 2 + 2 * b * x * (1 - x) + a * (1 - x) ^ 2) ≤
      A * x ^ 3 := by
  have hn := Nat.cast_pos (α := ℝ) |>.mpr (NeZero.pos N)
  have hp := sub_nonneg.mpr ((maximumGap_admits hl hu).le_range (NeZero.pos N) hu)
  have ht := mul_le_mul_of_nonneg_left (windowStiffness_lt hl).le hp
  have he := h N L hl hu
  dsimp only at he ⊢
  field_simp
  linarith only [he, ht]

/-- The finite inequality passes to the limiting shape. -/
theorem GapInterpolation.toShape (h : GapInterpolation a b) : ShapeInterpolation a b := by
  intro x hx
  rcases hx.1.eq_or_lt with rfl | hp
  · simp
  obtain ⟨M, R, hM, hm, hr, hu, ht⟩ := exists_aspect_sequence ⟨hp, hx.2⟩
  have hg := tendsto_gapShape hm (Eventually.of_forall fun i ↦ (hu i).1) ht
  have hd := ht.const_sub 1
  have hf := (((ht.pow 2).const_mul A).add ((ht.const_mul (2 * b)).mul hd)).add
    ((hd.pow 2).const_mul a)
  refine le_of_tendsto_of_tendsto (hg.mul hf) ((ht.pow 3).const_mul A) ?_
  filter_upwards [hr.eventually (eventually_ge_atTop 2)] with i hi
  exact h.density hi (hu i).1

private theorem ShapeInterpolation.quadratic (h : ShapeInterpolation a b) : a ≤ 1 := by
  let f (x : ℝ) := gapFactor x *
    (A * x ^ 2 + 2 * b * x * (1 - x) + a * (1 - x) ^ 2)
  have hc : Continuous f := by
    unfold f
    exact continuous_gapFactor.mul (by fun_prop)
  have ht : Tendsto f (𝓝[>] 0) (𝓝 a) := by
    simpa [f] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  apply le_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (ge_mem_nhds zero_lt_one)] with x (hx : 0 < x) hx'
  have hv := h x ⟨hx.le, hx'⟩
  rw [gapShape_eq hx.le] at hv
  apply le_of_mul_le_mul_left _ (mul_pos continuumStiffness_pos (pow_pos hx 3))
  unfold f
  linarith only [hv]

private theorem ShapeInterpolation.mixed (h : ShapeInterpolation a b) : b ≤ A := by
  let f (x : ℝ) := gapShape x * (2 * b * x + a * (1 - x))
  have hc : Continuous f := continuous_gapShape.mul (by fun_prop)
  have ht : Tendsto f (𝓝[<] 1) (𝓝 (2 * b)) := by
    simpa [f] using (hc.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))
  have hv : Tendsto (fun x : ℝ ↦ 2 * A * x ^ 3) (𝓝[<] 1) (𝓝 (2 * A)) := by
    have hi : Tendsto (fun x : ℝ ↦ x) (𝓝[<] 1) (𝓝 1) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using (hi.pow 3).const_mul (2 * A)
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < 2 by norm_num)
  refine le_of_tendsto_of_tendsto ht hv ?_
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (le_mem_nhds zero_lt_one)] with x (hx : x < 1) hx'
  have hi := h x ⟨hx', hx.le⟩
  have hu := le_of_max_le_right (gapShape_lower ⟨hx', hx.le⟩)
  apply le_of_mul_le_mul_right _ (sub_pos.mpr hx)
  unfold f
  linarith only [hi, mul_le_mul_of_nonneg_left hu (mul_nonneg continuumStiffness_pos.le
    (sq_nonneg x))]

/-- **Sharpness at all aspect ratios.** Each coefficient is individually
necessary, with no constraint on the sign or size of the other. -/
theorem shapeInterpolation_iff : ShapeInterpolation a b ↔ a ≤ 1 ∧ b ≤ A :=
  ⟨fun h ↦ ⟨h.quadratic, h.mixed⟩, fun h ↦ (gapInterpolation_of_le h.1 h.2).toShape⟩

/-- **Sharp finite-volume interpolation.** The same rectangle of
coefficients works in finite volume and in the thermodynamic limit. -/
theorem gapInterpolation_iff : GapInterpolation a b ↔ a ≤ 1 ∧ b ≤ A :=
  ⟨fun h ↦ shapeInterpolation_iff.mp h.toShape, fun h ↦ gapInterpolation_of_le h.1 h.2⟩

/-- **Best correction in the macroscopic denominator.** -/
theorem gapShape_quadratic_iff :
    (∀ x ∈ Set.Icc (0 : ℝ) 1, gapShape x * (1 + a * (1 - x) ^ 2) ≤ x ^ 3) ↔
      a ≤ A⁻¹ - 1 := by
  have he : ShapeInterpolation (A * (1 + a)) A ↔
      ∀ x ∈ Set.Icc (0 : ℝ) 1, gapShape x * (1 + a * (1 - x) ^ 2) ≤ x ^ 3 := by
    unfold ShapeInterpolation
    refine forall_congr' fun x ↦ forall_congr' fun _ ↦ ?_
    conv_rhs => rw [← mul_le_mul_iff_right₀ continuumStiffness_pos]
    ring_nf
  rw [← he, shapeInterpolation_iff, and_iff_left le_rfl, ← le_div_iff₀' continuumStiffness_pos,
    one_div, add_comm, ← le_sub_iff_add_le]

/-- The cubic estimate stays strict in the limit at every interior point. -/
theorem gapShape_lt_cube (hx : 0 < x) (hu : x < 1) : gapShape x < x ^ 3 := by
  have hp : 0 < gapShape x := lt_of_lt_of_le (by positivity)
    (gapShape_cubic_lower ⟨hx.le, hu.le⟩)
  have hd : 0 < A⁻¹ - 1 := sub_pos.mpr ((one_lt_inv₀ continuumStiffness_pos).mpr
    (by linarith only [continuumStiffness_bounds.2]))
  have hs := gapShape_quadratic_iff.mpr (le_refl (A⁻¹ - 1)) x ⟨hx.le, hu.le⟩
  linarith only [hs, mul_pos hp (mul_pos hd (pow_pos (sub_pos.mpr hu) 2))]

end MPSTensor.WState
