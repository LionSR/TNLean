/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.PVBS.WStateBlocking
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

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

open Real Filter BalancedIntervals
open scoped Topology

namespace MPSTensor.WState

open Dicke

variable {N L n : ℕ} [NeZero N]

/-- A uniform nearest-neighbour lower bound, using a chord of the
sine on `[0, π/6]` for rings of length at least three. -/
theorem nine_halves_lt_optimalGap_mul_sq (hN : 2 ≤ N) :
    9 / 2 < optimalGap N * (N : ℝ) ^ 2 := by
  rcases hN.eq_or_lt with h | h
  · subst N
    norm_num [optimalGap_two]
  have hn : 3 ≤ (N : ℝ) := by exact_mod_cast (show 3 ≤ N by omega)
  have hN' : (0 : ℝ) < N := by linarith
  have ht : (3 : ℝ) / N ≤ 1 := (div_le_one hN').mpr hn
  have hs := strictConcaveOn_sin_Icc.concaveOn.2
    (show 0 ∈ Set.Icc (0 : ℝ) π from ⟨le_rfl, pi_pos.le⟩)
    (show π / 6 ∈ Set.Icc (0 : ℝ) π from ⟨by positivity, by linarith [pi_pos]⟩)
    (sub_nonneg.mpr ht) (show (0 : ℝ) ≤ 3 / N by positivity) (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, sin_zero, sin_pi_div_six] at hs
  have hu : 9 / 2 ≤ pvbsOpenGap 1 N * (N : ℝ) ^ 2 := by
    rw [pvbsOpenGap_one,
      show π / (N : ℝ) = 2 * (3 / N * (π / 6)) by ring, cos_two_mul_eq_one_sub, sub_sub_cancel]
    calc
      (9 : ℝ) / 2 = 2 * (3 / N * (1 / 2)) ^ 2 * (N : ℝ) ^ 2 := by field_simp; ring
      _ ≤ _ := by gcongr
  exact hu.trans_lt (mul_lt_mul_of_pos_right (openGap_lt_optimalGap hN) (by positivity))

omit [NeZero N] in
/-- For every size and range we can choose a logical ring with an
admissible grouping and at most `6N/L` sites. The choice is
`⌈2N/(L-2)⌉` for `L ≥ 7`. -/
theorem exists_balanced_size (hL : 2 ≤ L) (hN : L ≤ N) :
    ∃ n, 2 ≤ n ∧ L * n ≤ 6 * N ∧ Fits N n 2 L := by
  by_cases h : L ≤ 6
  · exact ⟨N, hL.trans hN, Nat.mul_le_mul_right _ h,
      Or.inl ⟨dvd_refl _, Nat.mul_le_mul_right _ hL⟩⟩
  let n := 2 * N ⌈/⌉ (L - 2)
  have he (m : ℕ) : n ≤ m ↔ 2 * N ≤ (L - 2) * m := ceilDiv_le_iff_le_mul (by omega)
  have hn : 2 ≤ n := by
    by_contra! ht
    have := (he 1).mp (by omega)
    omega
  have hlow := (he n).mp le_rfl
  have hu : (L - 2) * (n - 1) < 2 * N :=
    Nat.lt_of_not_ge (fun hx ↦ (by omega : ¬n ≤ n - 1) ((he _).mpr hx))
  have hn' : 2 * n ≤ N := by
    have := Nat.mul_le_mul_right (n - 1) (show 5 ≤ L - 2 by omega)
    omega
  rw [Nat.mul_sub, mul_one, Nat.sub_mul] at hu
  rw [Nat.sub_mul] at hlow
  exact ⟨n, hn, by omega, Or.inr ⟨hn', by omega⟩⟩

/-- **Matching lower bound** with no divisibility hypothesis. -/
theorem maximumGap_cubic_lower (hL : 2 ≤ L) (hN : L ≤ N) :
    (L : ℝ) ^ 3 < 48 * maximumGap N 1 L * (N : ℝ) ^ 2 := by
  obtain ⟨n, hn, hsize, hfit⟩ := exists_balanced_size hL hN
  have : NeZero n := ⟨by omega⟩
  have hp : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hp' : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hbound : (L : ℝ) * n ≤ 6 * N := by exact_mod_cast hsize
  calc
    (L : ℝ) ^ 3 ≤ (6 * N / (n : ℝ)) ^ 3 := by gcongr; exact (le_div_iff₀ hp).mpr hbound
    _ = 48 * ((N : ℝ) / n * (9 / 2 / (n : ℝ) ^ 2)) * (N : ℝ) ^ 2 := by field_simp; ring
    _ < 48 * ((N : ℝ) / n * optimalGap n) * (N : ℝ) ^ 2 := by
      gcongr
      exact (div_lt_iff₀ (by positivity)).mpr (nine_halves_lt_optimalGap_mul_sq hn)
    _ ≤ _ := by gcongr; exact maximumGap_ge_optimalGap hn hN hfit

/-- **Matching powers** for the optimum over arbitrary interaction
families and the optimum over repeated positive contractions. -/
theorem maximumGap_cubic (hL : 2 ≤ L) (hN : L ≤ N) :
    (L : ℝ) ^ 3 / (48 * (N : ℝ) ^ 2) ≤ maximumGap N 1 L ∧
      maximumGap N 1 L ≤ ((1 + √3) * π ^ 2 / 6) * ((L : ℝ) ^ 3 / (N : ℝ) ^ 2) := by
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  constructor
  · apply (div_le_iff₀ (by positivity)).mpr
    linarith [maximumGap_cubic_lower hL hN]
  · have hu := (maximumGap_admits hL hN).cubic one_pos (by omega)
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
      (g := fun i ↦ 48 * maximumGap (M i) 1 (R i)) _ (by simpa using ht.const_mul 48)
    filter_upwards [h] with i hi
    have hb := (maximumGap_cubic hi.1 hi.2).1
    calc
      _ = 48 * ((R i : ℝ) ^ 3 / (48 * (M i : ℝ) ^ 2)) := by ring
      _ ≤ _ := by gcongr
  · intro ht
    apply squeeze_zero'
      (g := fun i ↦ ((1 + √3) * π ^ 2 / 6) * ((R i : ℝ) ^ 3 / (M i : ℝ) ^ 2)) _ _
      (by simpa using ht.const_mul ((1 + √3) * π ^ 2 / 6))
    · exact h.mono fun _ hi ↦ (maximumGap_pos hi.1 hi.2).le
    · exact h.mono fun _ hi ↦ (maximumGap_cubic hi.1 hi.2).2

end MPSTensor.WState
