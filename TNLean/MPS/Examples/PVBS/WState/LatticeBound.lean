/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.PVBS.WState.SharpDeficit

/-!
# A sharp lattice-corrected cubic inequality

There are two corrections to the pure cubic law. The square of
the omitted length has an optimal coefficient already forced by
the envelope at zero. With that coefficient fixed the greatest
possible shift of the two squares is `(5-√5)/2`. These are project
results.
-/

@[expose] public section

noncomputable section

open Filter Real
open scoped Topology

namespace MPSTensor.WState

open Dicke

variable {N L n k : ℕ} [NeZero N] [NeZero n] {x y : ℝ}


local notation "A" => continuumStiffness
local notation "c" => latticeShift
local notation "B" => (continuumStiffness⁻¹ - 1)

/-- The finite-volume inequality enjoys both corrections simultaneously. -/
theorem maximumGap_lattice (hl : 2 ≤ L) (hu : L ≤ N) :
    maximumGap N 1 L * ((N : ℝ) ^ 2 - c + B * ((N : ℝ) - L) ^ 2) ≤
      L * ((L : ℝ) ^ 2 - c) := by
  have hw := (windowStiffness_bounds hl).2.le
  have hd := sub_nonneg.mpr ((maximumGap_admits hl hu).le_range (NeZero.pos N) hu)
  have hs := (maximumGap_interpolation hl hu).1
  have he : A * ((N : ℝ) ^ 2 - c + B * ((N : ℝ) - L) ^ 2) =
      gapDenominator L ((N : ℝ) - L) + (A * ((L : ℝ) ^ 2 - c) - windowStiffness L) := by
    unfold gapDenominator
    have := continuumStiffness_pos
    field_simp
    ring
  apply le_of_mul_le_mul_left _ continuumStiffness_pos
  rw [mul_left_comm, he]
  linarith only [hs, mul_le_mul_of_nonneg_left hw hd]

private theorem fixed_correction {a b : ℝ}
    (h : ∀ (N : ℕ) [NeZero N] (L : ℕ), 2 ≤ L → L ≤ N →
      maximumGap N 1 L * ((N : ℝ) ^ 2 - a + b * ((N : ℝ) - L) ^ 2) ≤ L * ((L : ℝ) ^ 2 - a))
    (hl : 2 ≤ L) :
    windowStiffness L * (1 + b) ≤ (L : ℝ) ^ 2 - a := by
  let M (i : ℕ) := i + 1
  have hm : Tendsto M atTop atTop := tendsto_add_atTop_nat 1
  let _ : ∀ i, NeZero (M i) := fun _ ↦ ⟨Nat.succ_ne_zero _⟩
  have ht := tendsto_maximumGap_fixed hl hm
  have hn := tendsto_natCast_atTop_atTop (R := ℝ) |>.comp hm
  have hz := hn.const_div_atTop (L : ℝ)
  have hu := ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hn).const_div_atTop a
  have hf := ht.mul ((hu.const_sub 1).add (((hz.const_sub 1).pow 2).const_mul b))
  rw [sub_zero, one_pow, mul_one] at hf
  have hs : π ^ 2 * IntervalDispersion.stiffness L * (1 + b) ≤ L * ((L : ℝ) ^ 2 - a) := by
    apply le_of_tendsto hf
    filter_upwards [hm.eventually (eventually_ge_atTop L)] with i hi
    have := NeZero.pos (M i)
    refine le_trans (le_of_eq ?_) (h _ _ hl hi)
    simp only [Function.comp_apply]
    field_simp
  rw [windowStiffness, div_mul_eq_mul_div]
  exact (div_le_iff₀' (Nat.cast_pos.mpr (by omega))).mpr hs

/-- No fixed lattice shift permits a larger omission penalty. -/
theorem omission_penalty_le {a b : ℝ}
    (h : ∀ (N : ℕ) [NeZero N] (L : ℕ), 2 ≤ L → L ≤ N →
      maximumGap N 1 L * ((N : ℝ) ^ 2 - a + b * ((N : ℝ) - L) ^ 2) ≤ L * ((L : ℝ) ^ 2 - a)) :
    b ≤ B := by
  have hf := (IntervalDispersion.tendsto_stiffness.const_mul (π ^ 2)).mul_const (1 + b)
  have hz := ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).const_div_atTop a
  have hb : A * (1 + b) ≤ 1 := by
    refine le_of_tendsto_of_tendsto hf (by simpa using hz.const_sub 1 :
      Tendsto (fun i : ℕ ↦ 1 - a / (i : ℝ) ^ 2) atTop (𝓝 1)) ?_
    filter_upwards [eventually_ge_atTop 2] with L hl
    have hl' : 0 < (L : ℝ) := Nat.cast_pos.mpr (by omega)
    have hs := fixed_correction h hl
    rw [windowStiffness] at hs
    field_simp at hs ⊢
    linarith only [hs]
  rwa [← le_div_iff₀' continuumStiffness_pos, one_div, add_comm, ← le_sub_iff_add_le] at hb

/-- **Best omission penalty** if the squared lengths carry no shift. -/
theorem maximumGap_quadratic_iff {b : ℝ} :
    (∀ (N : ℕ) [NeZero N] (L : ℕ), 2 ≤ L → L ≤ N →
      maximumGap N 1 L * ((N : ℝ) ^ 2 + b * ((N : ℝ) - L) ^ 2) ≤ (L : ℝ) ^ 3) ↔
      b ≤ B := by
  constructor
  · intro h
    apply omission_penalty_le (a := 0)
    intro N hN L hl hu
    simpa only [sub_zero, show (L : ℝ) * L ^ 2 = (L : ℝ) ^ 3 by ring] using h N L hl hu
  intro h N hN L hl hu
  have hp := (maximumGap_admits hl hu).le_range (NeZero.pos N) hu
  linarith only [maximumGap_lattice hl hu,
    mul_le_mul_of_nonneg_right hp latticeShift_bounds.1.le,
    mul_le_mul_of_nonneg_left h (mul_nonneg (maximumGap_nonneg N 1 L)
      (sq_nonneg ((N : ℝ) - L)))]

/-- **Best common shift** of the two squared lengths at maximal omission penalty. -/
theorem maximumGap_lattice_iff {a : ℝ} :
    (∀ (N : ℕ) [NeZero N] (L : ℕ), 2 ≤ L → L ≤ N →
      maximumGap N 1 L * ((N : ℝ) ^ 2 - a + B * ((N : ℝ) - L) ^ 2) ≤ L * ((L : ℝ) ^ 2 - a))
    ↔ a ≤ c := by
  constructor
  · intro h
    apply ge_of_tendsto tendsto_latticeShift
    filter_upwards [eventually_ge_atTop 2] with L hl
    have hs := fixed_correction h hl
    rw [add_comm, sub_add_cancel, ← div_eq_mul_inv] at hs
    linarith only [hs]
  intro h N hN L hl hu
  have hp := (maximumGap_admits hl hu).le_range (NeZero.pos N) hu
  linarith only [maximumGap_lattice hl hu, mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hp)]

end MPSTensor.WState
