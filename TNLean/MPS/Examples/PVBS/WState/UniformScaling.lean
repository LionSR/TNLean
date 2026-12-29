/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.PVBS.WState.ShapeFactor
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

/-!
# A single relative asymptotic for all W ranges

The finite-window stiffness carries the discrete correction at bounded
length. The macroscopic factor carries the dependence on the limiting
fraction. Their product gives a sharp equivalent uniformly over the
entire range, with no assumption that the fraction converges. At
diverging range the stiffness can also be replaced by its continuum
value. These are project results.
-/

@[expose] public section

noncomputable section

open Filter Real
open scoped Topology

namespace MPSTensor.WState

open Dicke

variable {N L n k : ℕ} [NeZero N] [NeZero n] {x y : ℝ}


open IntervalDispersion Asymptotics

/-- Leading gap including the discrete correction to the stiffness. -/
def gapScale (N L : ℕ) : ℝ :=
  stiffness L * (π / N) ^ 2 * gapFactor ((L : ℝ) / N)

theorem gapScale_pos (hl : 2 ≤ L) (hu : L ≤ N) : 0 < gapScale N L := by
  have hn := Nat.cast_pos (α := ℝ) |>.mpr (NeZero.pos N)
  have := stiffness_pos hl
  exact mul_pos (by positivity) (gapFactor_pos ((div_le_one hn).mpr (Nat.cast_le.mpr hu)))

/-- **Uniform relative asymptotic.** A single volume cutoff works at
once for every interaction range, including bounded, critical and
macroscopic ranges and their crossovers. -/
theorem maximumGap_uniform_relative {ε : ℝ} (he : 0 < ε) :
    ∃ n₀, ∀ (N : ℕ) [NeZero N] (L : ℕ), n₀ ≤ N → (2 ≤ L ∧ L ≤ N) →
      |maximumGap N 1 L / gapScale N L - 1| < ε := by
  apply uniform_of_aspect
  intro M R hM x hx hm hmr ht
  have hv := (tendsto_gapFactor hm (Eventually.of_forall hmr) ht hx.1).div
    ((continuous_gapFactor.tendsto x).comp ht) (gapFactor_pos hx.2).ne'
  rw [div_self (gapFactor_pos hx.2).ne'] at hv
  filter_upwards [(Metric.tendsto_nhds.mp hv ε he)] with i hi
  simpa only [Real.dist_eq, Pi.div_apply, Function.comp_apply, div_div, gapScale] using hi

variable {ι : Type*} {l : Filter ι} {M R : ι → ℕ} [∀ i, NeZero (M i)]

/-- The equivalent holds for arbitrary, even oscillating, choices of range. -/
theorem maximumGap_isEquivalent_scale (hm : Tendsto M l atTop)
    (hl : ∀ᶠ i in l, 2 ≤ R i ∧ R i ≤ M i) :
    (fun i ↦ maximumGap (M i) 1 (R i)) ~[l] (fun i ↦ gapScale (M i) (R i)) := by
  refine (isEquivalent_iff_tendsto_one ?_).mpr (Metric.tendsto_nhds.mpr ?_)
  · exact hl.mono fun _ hi ↦ (gapScale_pos hi.1 hi.2).ne'
  intro ε he
  obtain ⟨n₀, h⟩ := maximumGap_uniform_relative he
  filter_upwards [hl, hm.eventually (eventually_ge_atTop n₀)] with i hi hu
  rw [Real.dist_eq]
  exact h _ _ hu hi

/-- **Continuum equivalent.** At all diverging ranges the one-variable
macroscopic envelope predicts even a vanishing gap to relative error
going to zero. No convergence of the range fraction is needed. -/
theorem maximumGap_isEquivalent_shape (hr : Tendsto R l atTop)
    (hu : ∀ᶠ i in l, R i ≤ M i) :
    (fun i ↦ maximumGap (M i) 1 (R i)) ~[l]
      (fun i ↦ M i * gapShape ((R i : ℝ) / M i)) := by
  have hm := tendsto_atTop_mono' l hu hr
  have hl := (hr.eventually (eventually_ge_atTop 2)).and hu
  refine (maximumGap_isEquivalent_scale hm hl).trans ?_
  have ha (i : ι) (h : 2 ≤ R i ∧ R i ≤ M i) :
      0 < gapFactor ((R i : ℝ) / M i) := gapFactor_pos
    ((div_le_one (Nat.cast_pos.mpr (NeZero.pos _))).mpr (Nat.cast_le.mpr h.2))
  refine (isEquivalent_iff_tendsto_one ?_).mpr ?_
  · filter_upwards [hl] with i hi
    have := ha i hi
    have := continuumStiffness_pos
    have : 0 < R i := by omega
    have := NeZero.pos (M i)
    rw [gapShape_eq (by positivity)]
    positivity
  have h := ((tendsto_stiffness.comp hr).const_mul (π ^ 2)).div_const continuumStiffness
  have he : π ^ 2 * ((1 + 3 / √5) / 24) / continuumStiffness = 1 :=
    div_self continuumStiffness_pos.ne'
  rw [he] at h
  refine h.congr' ?_
  filter_upwards [hl] with i hi
  have := ha i hi
  have := continuumStiffness_pos
  have : 0 < R i := by omega
  have := NeZero.pos (M i)
  simp only [Function.comp_apply, Pi.div_apply, gapScale]
  rw [gapShape_eq (by positivity)]
  field_simp

end MPSTensor.WState
