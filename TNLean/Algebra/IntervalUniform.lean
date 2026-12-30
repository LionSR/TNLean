/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.Algebra.IntervalIntensity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.SeriesBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Explicit finite-size bounds for the uniform window

We compute the fourth moment of displacements exactly. The fourth-order
cosine estimate then gives a relative loss bounded by `(πL/N)²/30`.
-/

@[expose] public section

noncomputable section

open Real Finset

namespace IntervalDispersion

variable {L N : ℕ}

/-- Fourth displacement moment, summed over ordered pairs. -/
theorem sum_fourth_coord_sub (L : ℕ) :
    ∑ i : Fin L, ∑ j : Fin L, (coord i - coord j) ^ 4 =
      (L : ℝ) ^ 2 * ((L : ℝ) ^ 2 - 1) * (2 * (L : ℝ) ^ 2 - 3) / 30 := by
  have hi (i : Fin L) :
      ∑ j : Fin L, (coord i - coord j) ^ 4 =
        L * coord i ^ 4 + 6 * coord i ^ 2 * (L * variance L) +
          L * rms L ^ 2 - (4 * ∑ j : Fin L, coord j ^ 3) * coord i := by
    simp only [show ∀ j : Fin L, (coord i - coord j) ^ 4 =
      coord i ^ 4 + (6 * coord i ^ 2) * coord j ^ 2 + coord j ^ 4 -
        (4 * coord i ^ 3) * coord j - 4 * coord i * coord j ^ 3 by intro j; ring,
      sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_coord, sum_sq_coord, sum_fourth_coord,
      sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  simp only [hi, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, sum_coord,
    sum_sq_coord, sum_fourth_coord, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [rms_sq, variance]
  ring

/-- Uniform-window energy difference between the vacuum and the
constant one-particle wave. -/
def uniformGap (N L : ℕ) : ℝ := L * (1 - uniformWeight N L)

/-- Unnormalized bound for the loss of intensity. -/
theorem intensity_loss_lower (L : ℕ) (t : ℝ) :
    t ^ 2 * ((L : ℝ) ^ 2 * variance L) * (1 - (2 * (L : ℝ) ^ 2 - 3) * t ^ 2 / 60) ≤
      (L : ℝ) ^ 2 - intensity L t := by
  have h := sum_le_sum (s := univ) fun i _ ↦ sum_le_sum (s := univ) fun j _ ↦
    show cos (t * (coord (i : Fin L) - coord (j : Fin L))) ≤
        1 - (t ^ 2 / 2) * (coord i - coord j) ^ 2 +
          (t ^ 4 / 24) * (coord i - coord j) ^ 4 by
      simpa only [mul_pow, div_mul_eq_mul_div] using
        cos_le_one_sub_sq_div_two_add_pow_four (t * (coord i - coord j))
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_sq_coord_sub,
    sum_fourth_coord_sub, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  unfold intensity variance
  unfold variance at h
  linarith only [h]

/-- Fourth-order lower bound, through the full aspect range. -/
theorem uniformGap_lower (hL : 0 < L) (hN : L ≤ N) :
    (π / N) ^ 2 * (L * variance L) *
      (1 - (2 * (L : ℝ) ^ 2 - 3) * (π / N) ^ 2 / 60) ≤ uniformGap N L := by
  have hp : 0 < (L : ℝ) := Nat.cast_pos.mpr hL
  have h := intensity_loss_lower L (π / N)
  rw [← uniformWeight_mul (hL.trans_le hN) hL] at h
  apply le_of_mul_le_mul_left _ hp
  unfold uniformGap
  linarith only [h]

/-- Relative loss with the discrete correction removed. -/
theorem uniformGap_lower_simple (hL : 0 < L) (hN : L ≤ N) :
    (π / N) ^ 2 * (L * variance L) *
      (1 - (π * ((L : ℝ) / N)) ^ 2 / 30) ≤ uniformGap N L := by
  have ha : 0 ≤ variance L := by
    have hl : 1 ≤ (L : ℝ) := by exact_mod_cast hL
    unfold variance
    nlinarith
  refine le_trans ?_ (uniformGap_lower hL hN)
  refine mul_le_mul_of_nonneg_left (sub_le_sub_left ?_ 1) (by positivity)
  rw [show π * ((L : ℝ) / N) = π / N * L by ring]
  linarith only [sq_nonneg (π / (N : ℝ))]

theorem uniformGap_pos (hL : 2 ≤ L) (hN : L ≤ N) : 0 < uniformGap N L := by
  have hp : 0 < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have h : π * ((L : ℝ) / N) ≤ π := mul_le_of_le_one_right pi_pos.le
    ((div_le_one hp).mpr (Nat.cast_le.mpr hN))
  have hu := pow_le_pow_left₀ (by positivity) (h.trans pi_lt_four.le) 2
  have ht : 0 < 1 - (π * ((L : ℝ) / N)) ^ 2 / 30 := by linarith
  have hv := variance_pos hL
  have hl : 0 < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  exact lt_of_lt_of_le (by positivity) (uniformGap_lower_simple (by omega) hN)

theorem uniformWeight_lt_one (hL : 2 ≤ L) (hN : L ≤ N) : uniformWeight N L < 1 :=
  sub_pos.mp (pos_of_mul_pos_right (uniformGap_pos hL hN) (Nat.cast_nonneg _))

end IntervalDispersion
