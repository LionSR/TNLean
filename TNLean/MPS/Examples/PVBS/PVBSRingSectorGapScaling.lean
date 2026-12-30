/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.PVBS.PVBSRingSectorGap
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-!
# Gap closing at fixed number and positive density

The sector gap is at most `2π/N` at every nontrivial filling. At finite
density it has an explicit inverse-length coefficient. At subextensive
particle count the natural scale is `k/N²`. The detuning is reset at a
half-turn, where the ground level is doubled.
-/

@[expose] public section

noncomputable section

open ManyBody ManyBody.Fermion Real Filter
open scoped Topology

namespace MPSTensor

variable {N k : ℕ}

/-- Half the angular separation of the lowest positive exchange,
measured in units of inverse length. -/
def pvbsRingDetuning (q : ℂ) (N : ℕ) : ℝ :=
  if |(q ^ N).arg| = π then π else π - |(q ^ N).arg|

/-- Physical excitation gap in the nonflat interior sectors on rings
of length at least three. On a double level choose the less costly
of the available neighbours. -/
def pvbsRingSectorGap (q : ℂ) (N k : ℕ) : ℝ :=
  if |(q ^ N).arg| = π then
    if k < 2 then pvbsRingSpacing q N (k + 1) π
    else if k + 1 < N then min (pvbsRingSpacing q N (k - 1) π) (pvbsRingSpacing q N (k + 1) π)
    else pvbsRingSpacing q N (k - 1) π
  else pvbsRingSpacing q N k (π - |(q ^ N).arg|)

/-- The finite-size coefficient is the actual gap above the full
ground space of the fixed-particle spin block. -/
theorem isGapped_numberSector_parentRingInteraction_pvbs_iff_le [NeZero N]
    {q : ℂ} (hq : q ≠ 0) (hN : 3 ≤ N) (hk : 0 < k) (hkN : k < N) {γ : ℝ} :
    IsGapped (numberSector (parentRingInteraction (pvbsTensor q) 2 N).hamiltonian k)
      (pvbsRingSectorEnergy q N k) γ ↔ γ ≤ pvbsRingSectorGap q N k := by
  rw [isGapped_numberSector_parentRingInteraction_pvbs_iff q (by omega) hkN.le,
    imp_iff_right hq, imp_iff_right hk, imp_iff_right hkN, pvbsRingSectorGap]
  split
  · split
    · simp [show ¬ 2 ≤ k by omega, show k + 1 < N by omega]
    · split
      · simp [show 2 ≤ k by omega, show k + 1 < N by omega, le_min_iff]
      · simp [show 2 ≤ k by omega, show ¬ k + 1 < N by omega]
  · exact Iff.rfl

private theorem exists_spacing (q : ℂ) (N k : ℕ) :
    ∃ j : ℕ, j ≤ k + 1 ∧ k ≤ j + 1 ∧
      (3 ≤ N → 0 < k → k < N → 0 < j ∧ j < N) ∧
      pvbsRingSectorGap q N k = pvbsRingSpacing q N j (pvbsRingDetuning q N) := by
  unfold pvbsRingSectorGap pvbsRingDetuning
  split
  · split
    · exact ⟨k + 1, by omega, by omega, by omega, rfl⟩
    · split
      · rcases le_total (pvbsRingSpacing q N (k - 1) π) (pvbsRingSpacing q N (k + 1) π) with h | h
        · exact ⟨k - 1, by omega, by omega, by omega, min_eq_left h⟩
        · exact ⟨k + 1, by omega, by omega, by omega, min_eq_right h⟩
      · exact ⟨k - 1, by omega, by omega, by omega, rfl⟩
  · exact ⟨k, by omega, by omega, by omega, rfl⟩

theorem pvbsRingDetuning_mem (q : ℂ) (N : ℕ) : pvbsRingDetuning q N ∈ Set.Ioc 0 π := by
  unfold pvbsRingDetuning
  split
  · exact ⟨pi_pos, le_rfl⟩
  · next h => exact ⟨sub_pos.mpr (lt_of_le_of_ne (Complex.abs_arg_le_pi _) h),
      sub_le_self _ (abs_nonneg _)⟩

/-- Uniform sector gap closing at every nonzero hopping, including
massive models and all phase twists. -/
theorem pvbsRingSectorGap_bounds {q : ℂ} (hq : q ≠ 0) (hN : 3 ≤ N) (hk : 0 < k) (hkN : k < N) :
    0 < pvbsRingSectorGap q N k ∧ pvbsRingSectorGap q N k ≤ 2 * π / N := by
  obtain ⟨j, _, _, hj, he⟩ := exists_spacing q N k
  obtain ⟨h₁, h₂⟩ := hj hN hk hkN
  obtain ⟨h₃, h₄⟩ := pvbsRingDetuning_mem q N
  rw [he]
  refine ⟨pvbsRingSpacing_pos hq h₁ h₂ h₃ h₄, ?_⟩
  have hv : 2 * ‖q‖ / (1 + ‖q‖ ^ 2) ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith only [sq_nonneg (‖q‖ - 1)]
  have hs : 0 ≤ sin (pvbsRingDetuning q N / N) := sin_nonneg_of_nonneg_of_le_pi
    (by positivity) ((div_le_self h₃.le (by exact_mod_cast (show 1 ≤ N by omega))).trans h₄)
  have hu := (sin_le (by positivity : 0 ≤ pvbsRingDetuning q N / (N : ℝ))).trans
    (div_le_div_of_nonneg_right h₄ (by positivity))
  rw [pvbsRingSpacing, mul_div_assoc 2 π]
  exact mul_le_mul ((mul_le_of_le_one_right (by positivity) (sin_le_one _)).trans
    (mul_le_of_le_one_right (by positivity) hv)) hu hs zero_le_two

private theorem tendsto_scaled_sin {b : ℕ → ℝ} {a : ℝ}
    (h : Tendsto b atTop (𝓝 a)) :
    Tendsto (fun n : ℕ ↦ n * sin (b n / n)) atTop (𝓝 a) := by
  have ht := (continuous_sinc.tendsto 0).comp (h.div_atTop tendsto_natCast_atTop_atTop)
  have he := h.mul ht
  rw [sinc_zero, mul_one] at he
  refine he.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  by_cases hz : b n = 0
  · simp [hz]
  rw [Function.comp_apply, sinc_of_ne_zero (div_ne_zero hz (by positivity))]
  field_simp

private theorem tendsto_spacing_factor {q : ℕ → ℂ} {r b : ℝ}
    (hr : Tendsto (fun n ↦ ‖q n‖) atTop (𝓝 r))
    (hb : Tendsto (fun n ↦ pvbsRingDetuning (q n) n) atTop (𝓝 b)) :
    Tendsto (fun n : ℕ ↦ 2 * (2 * ‖q n‖ / (1 + ‖q n‖ ^ 2)) *
      (n * sin (pvbsRingDetuning (q n) n / n))) atTop (𝓝 (2 * (2 * r / (1 + r ^ 2)) * b)) :=
  ((((hr.const_mul 2).div ((hr.pow 2).const_add 1) (by positivity)).const_mul 2).mul
    (tendsto_scaled_sin hb))

/-- Positive-density sector gaps close at inverse length with an
explicit coefficient, which may tend to zero at near half-turns. -/
theorem tendsto_mul_pvbsRingSectorGap {q : ℕ → ℂ} {k : ℕ → ℕ} {r b ρ : ℝ}
    (hr : Tendsto (fun n ↦ ‖q n‖) atTop (𝓝 r))
    (hb : Tendsto (fun n ↦ pvbsRingDetuning (q n) n) atTop (𝓝 b))
    (hρ : Tendsto (fun n ↦ k n / (n : ℝ)) atTop (𝓝 ρ)) :
    Tendsto (fun n : ℕ ↦ n * pvbsRingSectorGap (q n) n (k n))
      atTop (𝓝 (2 * (2 * r / (1 + r ^ 2)) * b * sin (ρ * π))) := by
  choose j hj hj' _ he using fun n ↦ exists_spacing (q n) n (k n)
  have ht : Tendsto (fun n ↦ j n / (n : ℝ)) atTop (𝓝 ρ) := by
    apply hρ.congr_dist
    have hz := (tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop 1
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_) hz
    rw [Real.dist_eq, ← sub_div, abs_div, abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [abs_sub_le_iff]
    have h₁ : (j n : ℝ) ≤ k n + 1 := by exact_mod_cast hj n
    have h₂ : (k n : ℝ) ≤ j n + 1 := by exact_mod_cast hj' n
    constructor <;> linarith
  have hs := (continuous_sin.tendsto _).comp (ht.mul_const π)
  refine ((tendsto_spacing_factor hr hb).mul hs).congr (fun n ↦ ?_)
  rw [Function.comp_apply, he n, pvbsRingSpacing, show j n / (n : ℝ) * π =
    j n * (π / n) by ring]
  ring

/-- Fixed or dilute filling without exact half-turn crossings.
This limit includes fixed `k`, diverging `k = o(N)`, and phases
converging arbitrarily fast to a crossing. -/
theorem tendsto_pvbsRingSectorGap_dilute {q : ℕ → ℂ} {k : ℕ → ℕ} {r b : ℝ}
    (hr : Tendsto (fun n ↦ ‖q n‖) atTop (𝓝 r))
    (hb : Tendsto (fun n ↦ pvbsRingDetuning (q n) n) atTop (𝓝 b))
    (hρ : Tendsto (fun n ↦ k n / (n : ℝ)) atTop (𝓝 0))
    (hk : ∀ᶠ n in atTop, 0 < k n) (hπ : ∀ᶠ n in atTop, |(q n ^ n).arg| ≠ π) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * pvbsRingSectorGap (q n) n (k n) / k n)
      atTop (𝓝 (2 * (2 * r / (1 + r ^ 2)) * b * π)) := by
  have hs := (continuous_sinc.tendsto _).comp (hρ.mul_const π)
  rw [zero_mul, sinc_zero] at hs
  have ht := (tendsto_spacing_factor hr hb).mul (hs.const_mul π)
  rw [mul_one] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 0, hk, hπ] with n hn hkn hπn
  rw [Function.comp_apply, sinc_of_ne_zero (by positivity), pvbsRingSectorGap,
    pvbsRingDetuning, ite_eq_right hπn, ite_eq_right hπn, pvbsRingSpacing,
    show k n / (n : ℝ) * π = k n * (π / n) by ring]
  field_simp

/-- The constant `2π` in the uniform inverse-length upper bound is
attained asymptotically at unit hopping and half filling. -/
theorem tendsto_mul_pvbsRingSectorGap_half :
    Tendsto (fun n : ℕ ↦ n * pvbsRingSectorGap 1 n (n / 2)) atTop (𝓝 (2 * π)) := by
  have hρ : Tendsto (fun n : ℕ ↦ ((n / 2 : ℕ) : ℝ) / n) atTop (𝓝 (1 / 2)) := by
    apply (tendsto_const_nhds (x := (1 / 2 : ℝ))).congr_dist
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg) ?_
      ((tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop 1)
    filter_upwards [eventually_gt_atTop 0] with n hn
    have h₁ : 2 * ((n / 2 : ℕ) : ℝ) ≤ n := by exact_mod_cast (show 2 * (n / 2) ≤ n by omega)
    have h₂ : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (show n ≤ 2 * (n / 2) + 1 by omega)
    rw [Real.dist_eq, abs_sub_le_iff]
    constructor <;> field_simp <;> linarith
  have h := tendsto_mul_pvbsRingSectorGap (q := fun _ ↦ 1) (r := 1) (b := π)
    (by simp) (by simp [pvbsRingDetuning, pi_ne_zero.symm]) hρ
  simpa only [show 2 * (2 * (1 : ℝ) / (1 + 1 ^ 2)) * π * sin (1 / 2 * π) = 2 * π by
    rw [show 1 / 2 * π = π / 2 by ring, sin_pi_div_two]; ring] using h

end MPSTensor
