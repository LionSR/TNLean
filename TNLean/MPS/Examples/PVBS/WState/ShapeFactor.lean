/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.PVBS.WState.Asymptotics
public import TNLean.MPS.Examples.PVBS.WState.FixedAspect

/-!
# Matching the finite window stiffness to the macroscopic W gap

Divide by the sharp finite-window scale. At positive limiting fraction
the quotient has a limit given by the macroscopic curve. At zero it
tends to one even for bounded or oscillating ranges. The two formulae
fit continuously together. These are project results.
-/

@[expose] public section

noncomputable section

open Filter Real
open scoped Topology

namespace MPSTensor.WState

open Dicke

variable {N L n k : ℕ} [NeZero N] [NeZero n] {x y : ℝ}


open IntervalDispersion Asymptotics

/-- Coefficient of `L³/N²` at diverging sublinear range. -/
def continuumStiffness : ℝ := π ^ 2 * ((1 + 3 / √5) / 24)

theorem continuumStiffness_pos : 0 < continuumStiffness := by
  unfold continuumStiffness
  positivity

/-- Dimensionless correction to the finite-window square-law estimate.
Its value at zero is the sublinear-range limit. -/
def gapFactor (x : ℝ) : ℝ :=
  if 0 < x then gapShape x / (continuumStiffness * x ^ 3) else 1

@[simp] theorem gapFactor_zero : gapFactor 0 = 1 := ite_eq_right (lt_irrefl _)

theorem gapShape_eq (hx : 0 ≤ x) :
    gapShape x = gapFactor x * continuumStiffness * x ^ 3 := by
  rcases hx.eq_or_lt with rfl | h
  · simp
  rw [gapFactor, ite_eq_left h, mul_assoc, div_mul_cancel₀ _ (mul_pos
    continuumStiffness_pos (pow_pos h _)).ne']

variable {ι : Type*} {l : Filter ι} {M R : ι → ℕ} [∀ i, NeZero (M i)]

/-- An asymptotically positive fraction forces the range to diverge. -/
theorem tendsto_range (hm : Tendsto M l atTop)
    (ht : Tendsto (fun i ↦ (R i : ℝ) / M i) l (𝓝 x)) (hx : 0 < x) :
    Tendsto R l atTop := by
  have h := ht.pos_mul_atTop hx (tendsto_natCast_atTop_atTop.comp hm)
  apply (tendsto_natCast_atTop_iff (R := ℝ)).mp
  refine h.congr (fun i ↦ ?_)
  exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne (M i)))

/-- Limit of the normalized finite-window scale. -/
theorem tendsto_stiffness_density (hr : Tendsto R l atTop)
    (ht : Tendsto (fun i ↦ (R i : ℝ) / M i) l (𝓝 x)) :
    Tendsto (fun i ↦ stiffness (R i) * (π / M i) ^ 2 / M i) l
      (𝓝 (continuumStiffness * x ^ 3)) := by
  have h := ((tendsto_stiffness.comp hr).const_mul (π ^ 2)).mul (ht.pow 3)
  refine h.congr' ?_
  filter_upwards [hr.eventually_gt_atTop 0] with i hi
  have := NeZero.pos (M i)
  simp only [Function.comp_apply]
  field_simp

/-- Convergence in units of the finite-window stiffness, including
arbitrary bounded or diverging ranges at zero fraction. -/
theorem tendsto_gapFactor (hm : Tendsto M l atTop)
    (hl : ∀ᶠ i in l, 2 ≤ R i ∧ R i ≤ M i)
    (ht : Tendsto (fun i ↦ (R i : ℝ) / M i) l (𝓝 x)) (hx : 0 ≤ x) :
    Tendsto (fun i ↦ maximumGap (M i) 1 (R i) / (stiffness (R i) * (π / M i) ^ 2)) l
      (𝓝 (gapFactor x)) := by
  rcases hx.eq_or_lt with rfl | hx
  · rw [gapFactor_zero]
    refine (isEquivalent_iff_tendsto_one ?_).mp
      (maximumGap_isEquivalent (hl.mono fun _ hi ↦ hi.1) ht)
    filter_upwards [hl] with i hi
    have := stiffness_pos hi.1
    have := NeZero.pos (M i)
    positivity
  rw [gapFactor, ite_eq_left hx]
  have hg := tendsto_gapShape hm (hl.mono fun _ hi ↦ hi.2) ht
  have hf := tendsto_stiffness_density (tendsto_range hm ht hx) ht
  refine (hg.div hf (mul_pos continuumStiffness_pos (pow_pos hx _)).ne').congr ?_
  intro i
  simp only [Pi.div_apply]
  exact div_div_div_cancel_right₀ (show (M i : ℝ) ≠ 0 from Nat.cast_ne_zero.mpr (NeZero.ne _)) _ _

/-- Integer examples approaching a given positive fraction from below. -/
theorem exists_aspect_sequence (hx : x ∈ Set.Ioc (0 : ℝ) 1) :
    ∃ (M R : ℕ → ℕ), (∀ i, NeZero (M i)) ∧ Tendsto M atTop atTop ∧
      Tendsto R atTop atTop ∧ (∀ i, R i ≤ M i ∧ (R i : ℝ) / M i ≤ x) ∧
      Tendsto (fun i ↦ (R i : ℝ) / M i) atTop (𝓝 x) := by
  let M (i : ℕ) := i + 1
  let R (i : ℕ) := ⌊x * M i⌋₊
  have hm : Tendsto M atTop atTop := tendsto_atTop_mono (fun i ↦ Nat.le_succ i) tendsto_id
  have ht : Tendsto (fun i ↦ (R i : ℝ) / M i) atTop (𝓝 x) :=
    (tendsto_nat_floor_mul_div_atTop hx.1.le).comp (tendsto_natCast_atTop_atTop.comp hm)
  let _ : ∀ i, NeZero (M i) := fun _ ↦ ⟨Nat.succ_ne_zero _⟩
  refine ⟨M, R, inferInstance, hm, tendsto_range hm ht hx.1, fun i ↦ ?_, ht⟩
  have hp := Nat.cast_pos (α := ℝ) |>.mpr (NeZero.pos (M i))
  have h := Nat.floor_le (mul_nonneg hx.1.le hp.le)
  exact ⟨Nat.cast_le.mp (h.trans (mul_le_of_le_one_left hp.le hx.2)), (div_le_iff₀ hp).mpr h⟩

theorem gapFactor_lower (hx : x ∈ Set.Ioc (0 : ℝ) 1) :
    (1 / (1 + 5 * x)) ^ 2 ≤ gapFactor x := by
  obtain ⟨M, R, hM, hm, hr, hu, ht⟩ := exists_aspect_sequence hx
  have hl := hr.eventually (eventually_ge_atTop 2)
  have hf := tendsto_gapFactor hm (hl.mono fun i hi ↦ ⟨hi, (hu i).1⟩) ht hx.1.le
  have hx' := hx.1
  have he : Tendsto (fun i ↦ (1 / (1 + 5 * ((R i : ℝ) / M i))) ^ 2)
      atTop (𝓝 ((1 / (1 + 5 * x)) ^ 2)) := by
    simpa only [one_div] using (((ht.const_mul 5).const_add 1).inv₀ (by positivity)).pow 2
  refine le_of_tendsto_of_tendsto he hf ?_
  filter_upwards [hl] with i hi
  have := stiffness_pos hi
  have := NeZero.pos (M i)
  rw [le_div_iff₀ (by positivity)]
  refine le_trans (le_of_eq ?_) (maximumGap_stiffness hi (hu i).1).1
  field_simp

theorem gapFactor_small_le (hx : x ≤ 1 / 16) : gapFactor x ≤ 1 := by
  rcases le_or_gt x 0 with h | h
  · rw [gapFactor, ite_eq_right h.not_gt]
  obtain ⟨M, R, hM, hm, hr, hu, ht⟩ := exists_aspect_sequence ⟨h, by linarith⟩
  have hl := hr.eventually (eventually_ge_atTop 2)
  refine le_of_tendsto (tendsto_gapFactor hm (hl.mono fun i hi ↦ ⟨hi, (hu i).1⟩) ht h.le) ?_
  filter_upwards [hl] with i hi
  have hp := Nat.cast_pos (α := ℝ) |>.mpr (NeZero.pos (M i))
  have hj := (div_le_iff₀ hp).mp ((hu i).2.trans hx)
  exact (maximumGap_ratio hi (by exact_mod_cast (show 16 * (R i : ℝ) ≤ M i by linarith))).2

theorem gapFactor_pos (hx : x ≤ 1) : 0 < gapFactor x := by
  rcases le_or_gt x 0 with h | h
  · rw [gapFactor, ite_eq_right h.not_gt]
    exact zero_lt_one
  exact lt_of_lt_of_le (by positivity) (gapFactor_lower ⟨h, hx⟩)

/-- The stiffness correction is continuous also at zero, where neither
the numerator nor the denominator in the quotient stays positive. -/
theorem continuous_gapFactor : Continuous gapFactor := by
  rw [continuous_iff_continuousAt]
  intro x
  rcases lt_trichotomy x 0 with h | rfl | h
  · refine (continuousAt_const (y := (1 : ℝ))).congr ?_
    filter_upwards [gt_mem_nhds h] with y hy
    exact (ite_eq_right hy.not_gt).symm
  · rw [ContinuousAt, gapFactor_zero]
    have hl : Tendsto (fun y : ℝ ↦ (1 / (1 + 5 * max y 0)) ^ 2) (𝓝 0) (𝓝 1) := by
      have h : ContinuousAt (fun y : ℝ ↦ (1 / (1 + 5 * max y 0)) ^ 2) 0 := by
        fun_prop (disch := norm_num)
      simpa using h.tendsto
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
    · filter_upwards [ge_mem_nhds (by norm_num : (0 : ℝ) < 1)] with y hy
      rcases le_or_gt y 0 with h | h
      · simp [gapFactor, max_eq_right h, h.not_gt]
      rw [max_eq_left h.le]
      exact gapFactor_lower ⟨h, hy⟩
    filter_upwards [ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 16)] with y hy
    exact gapFactor_small_le hy
  have hc : ContinuousAt (fun y ↦ gapShape y / (continuumStiffness * y ^ 3)) x :=
    continuous_gapShape.continuousAt.div (by fun_prop)
      (mul_pos continuumStiffness_pos (pow_pos h _)).ne'
  refine hc.congr ?_
  filter_upwards [lt_mem_nhds h] with y hy
  exact (ite_eq_left hy).symm

/-- **Cubic endpoint law** for the thermodynamic curve. -/
theorem tendsto_gapShape_cubic :
    Tendsto (fun x ↦ gapShape x / x ^ 3) (𝓝[>] 0) (𝓝 continuumStiffness) := by
  have ht := ((continuous_gapFactor.tendsto 0).mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))).mul_const continuumStiffness
  rw [gapFactor_zero, one_mul] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  rw [gapShape_eq hx.le, mul_div_cancel_right₀ _ (pow_ne_zero _ hx.ne')]

end MPSTensor.WState
