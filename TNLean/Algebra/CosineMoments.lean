/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.Algebra.IntervalDispersion
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp

/-!
# Trigonometric sums on intervals

The centered finite-difference formula gives the exact double
cosine sum. We use it both for a uniform estimate away from the
first lobe and for the Gram matrix of antiperiodic sine waves.
-/

@[expose] public section

noncomputable section

open Finset Real

namespace IntervalDispersion

variable {L N : ℕ} {t : ℝ}

/-- Reflection of a lattice cosine in the middle of the frequency band. -/
theorem cos_coord_reflect (i j : Fin L) (t : ℝ) :
    cos ((2 * π - t) * (coord i - coord j)) = cos (t * (coord i - coord j)) := by
  rw [coord_sub, show (2 * π - t) * ((i.val : ℝ) - j.val) =
      (((i.val : ℤ) - j.val : ℤ) : ℝ) * (2 * π) - t * (i.val - (j.val : ℝ)) by push_cast; ring,
    cos_int_mul_two_pi_sub]

/-- Pointwise monotonicity out to the first half-period. -/
theorem cos_coord_le (i j : Fin L) {u : ℝ} (ht : 0 ≤ t) (h : t ≤ u) (hu : u * L ≤ π) :
    cos (u * (coord i - coord j)) ≤ cos (t * (coord i - coord j)) := by
  rw [← cos_abs, ← cos_abs (t * _), abs_mul, abs_mul, abs_of_nonneg ht,
    abs_of_nonneg (ht.trans h)]
  have hd : |coord i - coord j| ≤ L := by linarith [abs_coord_sub_le i j]
  exact cos_le_cos_of_nonneg_of_le_pi (by positivity)
    ((mul_le_mul_of_nonneg_left hd (ht.trans h)).trans hu) (by gcongr)

/-- Centered Dirichlet sum, valid at all frequencies. -/
theorem sum_cos_mul_sin (L : ℕ) (a t : ℝ) :
    (∑ i : Fin L, cos (a + t * coord i)) * sin (t / 2) = cos a * sin (t * L / 2) := by
  let P (x : ℝ) := sin (a + t * x) / 2
  rw [sum_mul, sum_centered_diff L (fun x ↦ cos (a + t * x) * sin (t / 2)) P (by
    intro x
    unfold P
    rw [show a + t * (x + 1 / 2) = a + t * x + t / 2 by ring,
      show a + t * (x - 1 / 2) = a + t * x - t / 2 by ring,
      sin_add (a + t * x), sin_sub]
    ring)]
  unfold P
  rw [← mul_div_assoc, ← mul_div_assoc t (-(L : ℝ)), mul_neg, neg_div, ← sub_eq_add_neg,
    sin_add, sin_sub]
  ring

/-- Exact intensity of the constant vector on an interval. -/
theorem sum_cos_sub_mul_sq_sin (L : ℕ) (t : ℝ) :
    (∑ i : Fin L, ∑ j : Fin L, cos (t * (coord i - coord j))) * sin (t / 2) ^ 2 =
      sin (t * L / 2) ^ 2 := by
  have h (i : Fin L) :
      (∑ j : Fin L, cos (t * (coord i - coord j))) * sin (t / 2) =
        cos (t * coord i) * sin (t * L / 2) := by
    simp_rw [show ∀ j : Fin L, t * (coord i - coord j) = -(-(t * coord i) + t * coord j)
      from fun j ↦ by ring, cos_neg, sum_cos_mul_sin, cos_neg]
  rw [sq, ← mul_assoc, sum_mul, sum_congr rfl (fun i _ ↦ h i), ← sum_mul, mul_right_comm]
  have hu := sum_cos_mul_sin L 0 t
  simp only [zero_add, cos_zero, one_mul] at hu
  rw [hu, sq]

private theorem chord (hL : 2 ≤ L) (h : π ≤ t * L) (h' : t ≤ π) :
    √2 ≤ L * sin (t / 2) := by
  have hl : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hp : (0 : ℝ) < L := by linarith
  have ht : 2 / (L : ℝ) ≤ 1 := (div_le_one hp).mpr hl
  have hs := strictConcaveOn_sin_Icc.concaveOn.2
    (show 0 ∈ Set.Icc (0 : ℝ) π from ⟨le_rfl, pi_pos.le⟩)
    (show π / 4 ∈ Set.Icc (0 : ℝ) π from ⟨by positivity, by linarith [pi_pos]⟩)
    (sub_nonneg.mpr ht) (show (0 : ℝ) ≤ 2 / L by positivity) (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, sin_zero, sin_pi_div_four] at hs
  have hh : 2 / (L : ℝ) * (π / 4) ≤ t / 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hp]
    linarith
  have hb := hs.trans (sin_le_sin_of_le_of_le_pi_div_two
    (le_trans (neg_nonpos.mpr (by positivity)) (by positivity)) (by linarith) hh)
  simpa only [show (L : ℝ) * (2 / L * (√2 / 2)) = √2 by field_simp] using
    mul_le_mul_of_nonneg_left hb hp.le

/-- At and beyond `π/L` at least half the zero-frequency intensity is lost. -/
theorem sum_one_sub_cos_lower (hL : 2 ≤ L) (h : π ≤ t * L) (h' : t ≤ π) :
    (L : ℝ) ^ 2 / 2 ≤ ∑ i : Fin L, ∑ j : Fin L, (1 - cos (t * (coord i - coord j))) := by
  have hl : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have ht : 0 < t := pos_of_mul_pos_left (pi_pos.trans_le h) hl.le
  have hs := sin_pos_of_pos_of_lt_pi (half_pos ht) (by linarith [pi_pos])
  have hc := pow_le_pow_left₀ (sqrt_nonneg _) (chord hL h h') 2
  rw [sq_sqrt (by norm_num), mul_pow] at hc
  simp only [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  apply le_of_mul_le_mul_right _ (pow_pos hs 2)
  rw [sub_mul, sum_cos_sub_mul_sq_sin]
  linarith [sin_sq_le_one (t * L / 2)]

/-- Gram matrix for the translates of an antiperiodic sine on a ring. -/
theorem sum_sin_mul_sin (hN : 2 ≤ N) (a b : ℝ) :
    ∑ y : Fin N, sin (π / N * (a - y.val)) * sin (π / N * (b - y.val)) =
      N / 2 * cos (π / N * (a - b)) := by
  have hn : (1 : ℝ) < N := by exact_mod_cast (show 1 < N from hN)
  have hp : (0 : ℝ) < N := by linarith
  let t := π / (N : ℝ)
  let c := t * ((N : ℝ) - 1 - a - b)
  have he : ∑ y : Fin N, cos (c + 2 * t * coord y) = 0 := by
    have hi := sum_cos_mul_sin N c (2 * t)
    rw [mul_div_cancel_left₀ _ two_ne_zero, show 2 * t * N / 2 = π by
      unfold t; field_simp, sin_pi, mul_zero] at hi
    exact (mul_eq_zero.mp hi).resolve_right
      (sin_pos_of_pos_of_lt_pi (by positivity) (div_lt_self pi_pos hn)).ne'
  have hi (y : Fin N) : sin (t * (a - y.val)) * sin (t * (b - y.val)) =
      (cos (t * (a - b)) - cos (c + 2 * t * coord y)) / 2 := by
    rw [show t * (a - b) = t * (a - y.val) - t * (b - y.val) by ring,
      show c + 2 * t * coord y = -(t * (a - y.val) + t * (b - y.val)) by
        unfold c coord; ring, cos_neg, cos_sub, cos_add]
    ring
  change ∑ y : Fin N, sin (t * (a - y.val)) * sin (t * (b - y.val)) = _
  rw [sum_congr rfl (fun y _ ↦ hi y), ← sum_div, sum_sub_distrib, he, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  unfold t
  ring

end IntervalDispersion
