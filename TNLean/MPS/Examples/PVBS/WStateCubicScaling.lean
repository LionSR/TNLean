/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.PVBS.WState.CubicConstants

/-!
# The optimal W gap has cubic dependence on range

At fixed extensive width, the optimal gap at interaction length `L`
on an `N`-site ring is of order `L^3 / N^2`, uniformly in both
variables. This characterizes the threshold for a nonvanishing gap.
All lower bounds can be realized by translates of a single positive
contraction. These are project results.
-/

@[expose] public section

noncomputable section

open Real Filter
open scoped Topology

namespace MPSTensor.WState

open Dicke

variable {N L : ℕ} [NeZero N]

/-- **Matching powers** for the optimum over arbitrary interaction
families and the optimum over repeated positive contractions. -/
theorem maximumGap_cubic (hL : 2 ≤ L) (hN : L ≤ N) :
    cubicMinimum * ((L : ℝ) ^ 3 / (N : ℝ) ^ 2) ≤ maximumGap N 1 L ∧
      maximumGap N 1 L ≤ ((1 + √3) * π ^ 2 / 6) * ((L : ℝ) ^ 3 / (N : ℝ) ^ 2) := by
  constructor
  · exact (maximumGap_cubic_lower hL hN).1
  · have hn : 0 < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
    have hu := (maximumGap_admits hL hN).cubic one_pos (by omega)
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    linarith [show (0 : ℝ) ≤ (1 + √3) * π ^ 2 * L by positivity]

/-- A family of growing ranges gives a vanishing optimum exactly
when its cubed range is little-oh of the squared system size. -/
theorem tendsto_maximumGap_zero_iff {ι : Type*} {l : Filter ι} {M R : ι → ℕ}
    [∀ i, NeZero (M i)] (h : ∀ᶠ i in l, 2 ≤ R i ∧ R i ≤ M i) :
    Tendsto (fun i ↦ maximumGap (M i) 1 (R i)) l (𝓝 0) ↔
    Tendsto (fun i ↦ (R i : ℝ) ^ 3 / (M i : ℝ) ^ 2) l (𝓝 0) := by
  constructor
  · intro ht
    apply squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity)
      (g := fun i ↦ maximumGap (M i) 1 (R i) / cubicMinimum) _
      (by simpa using ht.div_const cubicMinimum)
    filter_upwards [h] with i hi
    have hc : 0 < cubicMinimum := by linarith only [cubicMinimum_bounds.1]
    exact (le_div_iff₀' hc).mpr (maximumGap_cubic hi.1 hi.2).1
  · intro ht
    apply squeeze_zero'
      (g := fun i ↦ ((1 + √3) * π ^ 2 / 6) * ((R i : ℝ) ^ 3 / (M i : ℝ) ^ 2)) _ _
      (by simpa using ht.const_mul ((1 + √3) * π ^ 2 / 6))
    · exact h.mono fun _ hi ↦ (maximumGap_pos hi.1 hi.2).le
    · exact h.mono fun _ hi ↦ (maximumGap_cubic hi.1 hi.2).2

end MPSTensor.WState
