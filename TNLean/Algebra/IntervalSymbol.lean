/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.Algebra.IntervalWeights
public import TNLean.Algebra.CosineMoments
import Mathlib.Analysis.SpecialFunctions.Trigonometric.SeriesBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Fourier loss of the optimal profile

The quadratic coefficient is exact. The relative error is at most
`(t L)²/12`, uniformly in length. At a sufficiently small frequency
the loss is smaller than that anywhere else up to the Nyquist frequency.
-/

@[expose] public section

noncomputable section

open Finset Real

namespace IntervalDispersion

variable {L : ℕ} {t θ : ℝ}

/-- Loss of Fourier intensity relative to zero frequency. -/
def loss (L : ℕ) (t : ℝ) : ℝ :=
  ∑ i : Fin L, ∑ j : Fin L, profile i * profile j * (1 - cos (t * (coord j - coord i)))

theorem loss_nonneg (hL : 2 ≤ L) (t : ℝ) : 0 ≤ loss L t :=
  sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ mul_nonneg
    (mul_pos (profile_pos hL _) (profile_pos hL _)).le (sub_nonneg.mpr (cos_le_one _))

theorem mass_sq_sub_loss (hL : 2 ≤ L) (t : ℝ) : mass L ^ 2 - loss L t =
    ∑ i : Fin L, ∑ j : Fin L, profile i * profile j * cos (t * (coord j - coord i)) := by
  simp only [loss, mul_sub, mul_one, sum_sub_distrib, ← mul_sum, ← sum_mul, sum_profile hL,
    sub_sub_cancel, sq]

/-- Odd part of the symbol vanishes, also in the presence of a real drift. -/
theorem sum_sin_eq_zero (L : ℕ) (t : ℝ) :
    ∑ i : Fin L, ∑ j : Fin L, profile i * profile j * sin (t * (coord j - coord i)) = 0 := by
  suffices he : (∑ i : Fin L, ∑ j : Fin L,
      profile i * profile j * sin (t * (coord j - coord i))) =
      -∑ i : Fin L, ∑ j : Fin L,
        profile i * profile j * sin (t * (coord j - coord i)) by linarith
  conv_lhs => rw [sum_comm]
  simp only [← sum_neg_distrib]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
  rw [← neg_sub (coord j), mul_neg, sin_neg, mul_neg, mul_comm (profile j)]

private theorem weighted_sq (hL : 2 ≤ L) (t a : ℝ) :
    ∑ i : Fin L, ∑ j : Fin L,
      profile i * profile j * (a * ((t * (coord j - coord i)) ^ 2 / 2)) =
      a * (stiffness L * t ^ 2) := by
  simp_rw [
    show ∀ i j : Fin L, profile i * profile j * (a * ((t * (coord j - coord i)) ^ 2 / 2)) =
      a * t ^ 2 / 2 * (profile i * profile j * (coord i - coord j) ^ 2) by
        intro i j; ring]
  simp only [← mul_sum, sum_sq_sub_profile hL]
  ring

theorem loss_le (hL : 2 ≤ L) (t : ℝ) : loss L t ≤ stiffness L * t ^ 2 := by
  rw [← one_mul (stiffness L * _), ← weighted_sq hL]
  refine sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦
    mul_le_mul_of_nonneg_left ?_ (mul_pos (profile_pos hL _) (profile_pos hL _)).le
  linarith [one_sub_sq_div_two_le_cos (x := t * (coord j - coord i))]

/-- Uniform relative error, valid without a frequency restriction. -/
theorem loss_lower (hL : 2 ≤ L) (t : ℝ) :
    (1 - (t * L) ^ 2 / 12) * (stiffness L * t ^ 2) ≤ loss L t := by
  rw [← weighted_sq hL]
  refine sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦
    mul_le_mul_of_nonneg_left ?_ (mul_pos (profile_pos hL _) (profile_pos hL _)).le
  have hd : (coord j - coord i) ^ 2 ≤ (L : ℝ) ^ 2 :=
    sq_le_sq.mpr (by
      rw [abs_of_nonneg (Nat.cast_nonneg L : (0 : ℝ) ≤ L)]
      linarith [abs_coord_sub_le j i])
  have hx : (t * (coord j - coord i)) ^ 2 ≤ (t * L) ^ 2 := by
    rw [mul_pow, mul_pow]
    exact mul_le_mul_of_nonneg_left hd (sq_nonneg _)
  linarith only [cos_le_one_sub_sq_div_two_add_pow_four (t * (coord j - coord i)),
    mul_le_mul_of_nonneg_left hx (sq_nonneg (t * (coord j - coord i)))]

theorem loss_pos (hL : 2 ≤ L) (ht : 0 < t) (hs : t * L ≤ 1) : 0 < loss L t := by
  have hp : 0 < 1 - (t * L) ^ 2 / 12 := by
    linarith [pow_le_one₀ (by positivity) hs (n := 2)]
  exact (mul_pos hp (mul_pos (stiffness_pos hL) (pow_pos ht 2))).trans_le (loss_lower hL _)

theorem rms_le_sq_div_eight (L : ℕ) (hL : 2 ≤ L) : rms L ≤ (L : ℝ) ^ 2 / 8 := by
  have hl : 2 ≤ (L : ℝ) := by exact_mod_cast hL
  apply sqrt_le_iff.mpr
  exact ⟨by positivity, by linarith [show (4 : ℝ) ≤ (L : ℝ) ^ 2 by nlinarith,
    show (0 : ℝ) ≤ (L : ℝ) ^ 4 by positivity]⟩

theorem loss_le_mass_sq (hL : 2 ≤ L) (ht : 0 ≤ t) (hs : t * L ≤ 1) :
    loss L t ≤ mass L ^ 2 / 8 := by
  refine (loss_le hL t).trans ?_
  rw [← mass_sq_mul hL]
  calc
    _ ≤ mass L ^ 2 * (L ^ 2 / 8) * t ^ 2 := by gcongr; exact rms_le_sq_div_eight L hL
    _ = mass L ^ 2 / 8 * (t * L) ^ 2 := by ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ (by positivity) hs)

private theorem loss_mono (hL : 2 ≤ L) (ht : 0 ≤ t) (h : t ≤ θ) (hθ : θ * L ≤ π) :
    loss L t ≤ loss L θ := by
  refine sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦
    mul_le_mul_of_nonneg_left (sub_le_sub_left ?_ _)
      (mul_pos (profile_pos hL _) (profile_pos hL _)).le
  rw [← cos_abs, ← cos_abs (t * _), abs_mul, abs_mul, abs_of_nonneg ht,
    abs_of_nonneg (ht.trans h)]
  have hd : |coord j - coord i| ≤ L := by linarith [abs_coord_sub_le j i]
  exact cos_le_cos_of_nonneg_of_le_pi (by positivity)
    ((mul_le_mul_of_nonneg_left hd (ht.trans h)).trans hθ) (by gcongr)

/-- Uniform separation of the tail of the Fourier band. -/
theorem loss_tail (hL : 2 ≤ L) (h : π ≤ θ * L) (hθ : θ ≤ π) :
    (L : ℝ) / 8 ≤ loss L θ := by
  have hl : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  apply le_of_mul_le_mul_left _ hl
  calc
    _ = 1 / 4 * ((L : ℝ) ^ 2 / 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_one_sub_cos_lower hL h hθ) (by norm_num)
    _ ≤ L * loss L θ := by
      unfold loss
      rw [sum_comm (f := fun i j : Fin L ↦ profile i * profile j *
        (1 - cos (θ * (coord j - coord i))))]
      simp only [mul_sum]
      refine sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (profile_mul_lower hL j i)
        (sub_nonneg.mpr (cos_le_one _))

theorem loss_le_of_le (hL : 2 ≤ L) (ht : 0 ≤ t) (hs : t * L ≤ 1)
    (h : t ≤ θ) (hθ : θ ≤ π) : loss L t ≤ loss L θ := by
  rcases le_total (θ * L) π with h' | h'
  · exact loss_mono hL ht h h'
  exact (loss_le_mass_sq hL ht hs).trans ((div_le_div_of_nonneg_right (mass_sq_le hL)
    (by norm_num)).trans (loss_tail hL h' hθ))

end IntervalDispersion
