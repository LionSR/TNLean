/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Tactic.FieldSimp

/-!
# Sine averages on a subinterval of a half-period

A block of eligible translates gives a double sine sum. Its ratio
to the sine at the starting site is largest at a boundary, where
the estimate reduces to concavity on a single half-period.
-/

@[expose] public section

noncomputable section

open Real Finset

namespace IntervalDispersion

variable {a b u v : ℝ}

private theorem sin_chord (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ π) :
    a * sin b ≤ b * sin a := by
  rcases (ha.trans hab).eq_or_lt with h | h
  · simp [← h]
  have ht := (div_le_one h).mpr hab
  have hs := strictConcaveOn_sin_Icc.concaveOn.2
    (show 0 ∈ Set.Icc (0 : ℝ) π from ⟨le_rfl, pi_pos.le⟩)
    (show b ∈ Set.Icc (0 : ℝ) π from ⟨h.le, hb⟩)
    (sub_nonneg.mpr ht) (div_nonneg ha h.le) (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, sin_zero, div_mul_cancel₀ _ h.ne'] at hs
  rw [div_mul_eq_mul_div, div_le_iff₀ h, mul_comm (sin a)] at hs
  exact hs

/-- Boundary case of the subinterval comparison. -/
theorem sin_boundary (hb : 0 ≤ b) (ha : b ≤ a) (h : a + b ≤ π) :
    2 * a * sin b * sin (a + b) ≤ (a + b) * sin a * sin (2 * b) := by
  have ht := sin_chord (sub_nonneg.mpr ha) (show a - b ≤ a + b by linarith) h
  have hs := sin_nonneg_of_nonneg_of_le_pi hb (by linarith)
  rw [sin_sub, sin_add] at ht
  rw [sin_add, sin_two_mul]
  linarith only [mul_le_mul_of_nonneg_left ht hs]

private theorem sin_shift (hb : 0 ≤ b) (ha : 0 ≤ a)
    (hu : b ≤ u) (hp : u ≤ π) (he : a ≤ π) :
    sin (u + a) * sin b ≤ sin (b + a) * sin u := by
  have h := mul_nonneg (sin_nonneg_of_nonneg_of_le_pi ha he)
      (sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hu) (show u - b ≤ π by linarith))
  rw [sin_sub] at h
  rw [sin_add, sin_add]
  linarith only [h]

/-- Comparison for a translated block with angular half-length `a`,
and a subinterval of allowed shifts of angular half-length `b`.
The starting phase `v` lies between the two extreme choices. -/
theorem sin_arc_le (hb : 0 < b) (ha : b ≤ a) (hu : 2 * b ≤ u) (hp : u + 2 * a ≤ π)
    (hv : u ≤ v) (hv' : v ≤ u + 2 * (a - b)) :
    2 * a * sin b * sin (u + (a - b)) ≤ (a + b) * sin a * sin v := by
  have h : 0 < sin (2 * b) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hs (x : ℝ) (hx : 2 * b ≤ x) (hy : x ≤ π) :
      2 * a * sin b * sin (x + (a - b)) ≤ (a + b) * sin a * sin x := by
    have ht := sin_shift (show 0 ≤ 2 * b by linarith) (sub_nonneg.mpr ha) hx hy (by linarith)
    rw [show 2 * b + (a - b) = a + b by ring] at ht
    have h₁ := mul_le_mul_of_nonneg_right (sin_boundary hb.le ha (by linarith))
      (sin_nonneg_of_nonneg_of_le_pi (by linarith) hy)
    have h₂ := mul_le_mul_of_nonneg_left ht
      (mul_nonneg (by linarith : 0 ≤ 2 * a) (sin_nonneg_of_nonneg_of_le_pi hb.le (by linarith)))
    apply le_of_mul_le_mul_right _ h
    linarith only [h₁, h₂]
  have hc := mul_nonneg (show 0 ≤ a + b by linarith)
    (sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ a) (by linarith))
  rcases le_total v (π / 2) with h | h
  · exact (hs u hu (by linarith)).trans (mul_le_mul_of_nonneg_left
      (sin_le_sin_of_le_of_le_pi_div_two (by linarith) h hv) hc)
  rw [← sin_pi_sub v, ← sin_pi_sub (u + _), show π - (u + (a - b)) =
    (π - (u + 2 * (a - b))) + (a - b) by ring]
  exact (hs _ (by linarith) (by linarith)).trans (mul_le_mul_of_nonneg_left
    (sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)) hc)

end IntervalDispersion
