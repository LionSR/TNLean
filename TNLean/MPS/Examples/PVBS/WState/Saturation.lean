/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.PVBS.WState.LossUpper

/-!
# Quantitative saturation of the cubic W gap

The relative error in the cubic upper bound is comparable to the
square of the omitted fraction. The constants are best possible.
Consequently asymptotic equality is equivalent to retaining an
asymptotically full fraction of the ring. These are project results.
-/

@[expose] public section

noncomputable section

open Filter Real
open scoped Topology

namespace MPSTensor.WState

open Dicke

variable {N L n k : ℕ} [NeZero N] [NeZero n] {x y : ℝ}


/-- The full range of uniform two-sided constants. The lower constant
is forced by diverging sublinear ranges and the upper by a single
three-site ring. -/
theorem cubicLoss_bounds_iff {a b : ℝ} :
    (∀ (N : ℕ) [NeZero N] (L : ℕ), 2 ≤ L → L ≤ N →
      let y := 1 - (L : ℝ) / N
      cubicLoss N L ∈ Set.Icc (a * y ^ 2) (b * y ^ 2)) ↔
        a ≤ 1 - continuumStiffness ∧ 9 / 4 ≤ b := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · let R (i : ℕ) := i + 1
      let M (i : ℕ) := R i ^ 2
      let _ : ∀ i, NeZero (M i) := fun i ↦ ⟨pow_ne_zero _ (Nat.succ_ne_zero i)⟩
      have hr : Tendsto R atTop atTop := tendsto_add_atTop_nat 1
      have ht : Tendsto (fun i ↦ (R i : ℝ) / M i) atTop (𝓝 0) := by
        refine ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hr).inv_tendsto_atTop.congr
          fun i ↦ ?_
        change (R i : ℝ)⁻¹ = _
        unfold M
        rw [Nat.cast_pow]
        have hp : 0 < R i := Nat.succ_pos i
        field_simp
      have hf := ((ht.const_sub 1).pow 2).const_mul a
      rw [sub_zero, one_pow, mul_one] at hf
      refine le_of_tendsto_of_tendsto hf ((tendsto_maximumGap_cubic hr ht).const_sub 1) ?_
      filter_upwards [hr.eventually (eventually_ge_atTop 2)] with i hi
      have hu : R i ≤ M i := by unfold M; nlinarith
      exact (h _ _ hi hu).1
    have hb := (h 3 2 le_rfl (by decide)).2
    norm_num [cubicLoss, maximumGap_two (by decide : 2 ≤ 3), optimalGap_three] at hb
    linarith
  rintro ⟨ha, hb⟩ N hN L hl hu
  have he : 1 - (L : ℝ) / N = ((N : ℝ) - L) / N := by
    rw [sub_div, div_self (Nat.cast_ne_zero.mpr (NeZero.ne N))]
  dsimp only
  rw [he]
  exact ⟨(mul_le_mul_of_nonneg_right ha (sq_nonneg _)).trans (cubicLoss_lower hl hu),
    (cubicLoss_upper hl hu).1.trans (mul_le_mul_of_nonneg_right hb (sq_nonneg _))⟩

/-- **Near equality forces near-full range**, with no assumption of
convergence of the range fraction. -/
theorem tendsto_cubic_ratio_one_iff {ι : Type*} {l : Filter ι} {M R : ι → ℕ}
    [∀ i, NeZero (M i)] (h : ∀ᶠ i in l, 2 ≤ R i ∧ R i ≤ M i) :
    Tendsto (fun i ↦ (M i : ℝ) ^ 2 * maximumGap (M i) 1 (R i) / (R i : ℝ) ^ 3) l (𝓝 1) ↔
      Tendsto (fun i ↦ (R i : ℝ) / M i) l (𝓝 1) := by
  let u (i) := 1 - (R i : ℝ) / M i
  have hv := (cubicLoss_bounds_iff (a := 1 - continuumStiffness) (b := 9 / 4)).mpr
    ⟨le_rfl, le_rfl⟩
  have hz : ∀ᶠ i in l, 0 ≤ u i := h.mono fun i hi ↦ sub_nonneg.mpr
    ((div_le_one (Nat.cast_pos.mpr (NeZero.pos (M i)))).mpr (Nat.cast_le.mpr hi.2))
  constructor
  · intro ht
    have hp : 0 < 1 - continuumStiffness := by linarith only [continuumStiffness_bounds.2]
    have he : Tendsto (fun i ↦ u i ^ 2) l (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ sq_nonneg _) ?_
        (g := fun i ↦ cubicLoss (M i) (R i) / (1 - continuumStiffness))
        (by simpa [cubicLoss] using (ht.const_sub 1).div_const (1 - continuumStiffness))
      exact h.mono fun _ hi ↦ (le_div_iff₀' hp).mpr (hv _ _ hi.1 hi.2).1
    have hs := he.sqrt.const_sub 1
    rw [sqrt_zero, sub_zero] at hs
    refine hs.congr' ?_
    filter_upwards [hz] with i hi
    rw [sqrt_sq hi]
    exact sub_sub_cancel _ _
  intro ht
  have hu : Tendsto (fun i ↦ 9 / 4 * u i ^ 2) l (𝓝 0) := by
    simpa using ((ht.const_sub 1).pow 2).const_mul (9 / 4)
  have hl := squeeze_zero' (f := fun i ↦ cubicLoss (M i) (R i))
    (h.mono fun _ hi ↦ cubicLoss_nonneg hi.1 hi.2)
    (h.mono fun _ hi ↦ (hv _ _ hi.1 hi.2).2) hu
  simpa [cubicLoss] using hl.const_sub 1

end MPSTensor.WState
