/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.Algebra.IntervalDispersion
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Positive extremizer for dispersion on an interval

The maximizing vector is a quadratic in the position, symmetric and
strictly positive. Its smallest entry is uniformly separated from
half its own mean, which controls the ends of a truncated hopping sum.
-/

@[expose] public section

noncomputable section

open Finset
open scoped Real

namespace IntervalDispersion

variable {L : ℕ}

/-- Total weight of the unit extremizer. -/
def mass (L : ℕ) : ℝ := √(stiffness L / rms L)

/-- Unit vector proportional to the squared radius plus its RMS. -/
def profile (i : Fin L) : ℝ := (coord i ^ 2 + rms L) / (2 * rms L * mass L)

theorem mass_pos (hL : 2 ≤ L) : 0 < mass L :=
  Real.sqrt_pos.mpr (div_pos (stiffness_pos hL) (rms_pos hL))

theorem mass_sq (hL : 2 ≤ L) : mass L ^ 2 = stiffness L / rms L :=
  Real.sq_sqrt (div_pos (stiffness_pos hL) (rms_pos hL)).le

theorem mass_sq_mul (hL : 2 ≤ L) : mass L ^ 2 * rms L = stiffness L := by
  rw [mass_sq hL, div_mul_cancel₀ _ (rms_pos hL).ne']

theorem mass_sq_le (hL : 2 ≤ L) : mass L ^ 2 ≤ L := by
  rw [mass_sq hL, div_le_iff₀ (rms_pos hL), stiffness]
  linarith [mul_le_mul_of_nonneg_left (variance_le_rms hL) (Nat.cast_nonneg L : (0 : ℝ) ≤ L)]

theorem profile_pos (hL : 2 ≤ L) (i : Fin L) : 0 < profile i :=
  div_pos (add_pos_of_nonneg_of_pos (sq_nonneg _) (rms_pos hL))
    (mul_pos (mul_pos two_pos (rms_pos hL)) (mass_pos hL))

@[simp] theorem profile_rev (i : Fin L) : profile i.rev = profile i := by
  simp only [profile, coord_rev, neg_sq]

theorem sum_profile (hL : 2 ≤ L) : ∑ i : Fin L, profile i = mass L := by
  simp only [profile, ← sum_div, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, sum_sq_coord]
  have := rms_pos hL
  have := mass_pos hL
  rw [div_eq_iff (by positivity)]
  linarith only [show mass L ^ 2 * rms L = L * (variance L + rms L) / 2 from mass_sq_mul hL]

theorem sum_sq_profile (hL : 2 ≤ L) : ∑ i : Fin L, profile i ^ 2 = 1 := by
  simp only [profile, div_pow, ← sum_div, add_sq, ← pow_mul, sum_add_distrib, ← sum_mul,
    ← mul_sum, sum_sq_coord, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    show 2 * 2 = (4 : ℕ) from rfl, sum_fourth_coord]
  have := rms_pos hL
  have := mass_pos hL
  rw [div_eq_iff (by positivity)]
  have he : mass L ^ 2 * rms L = L * (variance L + rms L) / 2 := mass_sq_mul hL
  linarith only [congrArg (· * rms L) he]

theorem sum_profile_mul_coord (L : ℕ) : ∑ i : Fin L, profile i * coord i = 0 := by
  have h := Equiv.sum_comp (Fin.revPerm (n := L)) fun i ↦ profile i * coord i
  simp only [Fin.revPerm_apply, profile_rev, coord_rev, mul_neg, sum_neg_distrib] at h
  linarith

theorem sum_profile_mul_sq (hL : 2 ≤ L) :
    ∑ i : Fin L, profile i * coord i ^ 2 = mass L * rms L := by
  simp only [profile, div_mul_eq_mul_div, ← sum_div, add_mul, ← pow_add, sum_add_distrib,
    ← mul_sum, sum_sq_coord, show 2 + 2 = (4 : ℕ) from rfl, sum_fourth_coord]
  have := rms_pos hL
  have := mass_pos hL
  rw [div_eq_iff (by positivity)]
  have he : mass L ^ 2 * rms L = L * (variance L + rms L) / 2 := mass_sq_mul hL
  linarith only [congrArg (· * rms L) he]

/-- Eigenvector identity for the squared-distance kernel. -/
theorem sum_sq_sub_mul_profile (hL : 2 ≤ L) (i : Fin L) :
    ∑ j : Fin L, (coord i - coord j) ^ 2 * profile j =
      2 * stiffness L * profile i := by
  simp_rw [sub_sq, add_mul, sub_mul, mul_assoc,
    mul_comm (coord _) (profile _), mul_comm (coord _ ^ 2) (profile _)]
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul,
    sum_profile_mul_coord, sum_profile_mul_sq hL, sum_profile hL]
  have := rms_pos hL
  have := mass_pos hL
  rw [← mass_sq_mul hL, profile]
  field_simp
  ring

theorem sum_sq_sub_profile (hL : 2 ≤ L) :
    ∑ i : Fin L, ∑ j : Fin L, profile i * profile j * (coord i - coord j) ^ 2 =
      2 * stiffness L := by
  simp_rw [mul_assoc, mul_comm (profile _) (_ ^ 2), ← mul_sum,
    sum_sq_sub_mul_profile hL, mul_left_comm (profile _) (2 * stiffness _), ← sq,
    ← mul_sum, sum_sq_profile hL, mul_one]

theorem half_le_mul_mass (hL : 2 ≤ L) (i : Fin L) : 1 / 2 ≤ profile i * mass L := by
  have := rms_pos hL
  have := mass_pos hL
  rw [profile]
  field_simp
  linarith [sq_nonneg (coord i)]

/-- Only a two-point interval has constant squared radius. -/
theorem mass_sq_le_eleven_twelfths (hL : 3 ≤ L) : mass L ^ 2 ≤ (L : ℝ) * (11 / 12) := by
  have ht := mul_le_mul_of_nonneg_left (variance_mul_le_rms hL)
    (Nat.cast_nonneg L : (0 : ℝ) ≤ L)
  rw [mass_sq (by omega), div_le_iff₀ (rms_pos (by omega)), stiffness]
  linarith

theorem profile_mul_lower (hL : 2 ≤ L) (i j : Fin L) : 1 / 4 ≤ L * (profile i * profile j) := by
  calc
    (1 : ℝ) / 4 = 1 / 2 * (1 / 2) := by norm_num
    _ ≤ profile i * mass L * (profile j * mass L) := by
      have := profile_pos hL i
      have := mass_pos hL
      gcongr <;> exact half_le_mul_mass hL _
    _ = mass L ^ 2 * (profile i * profile j) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mass_sq_le hL)
      (mul_pos (profile_pos hL i) (profile_pos hL j)).le

end IntervalDispersion
