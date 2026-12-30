/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.Algebra.SineArc
public import TNLean.Algebra.CosineMoments
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Algebra.BigOperators.Field

/-!
# A double sine estimate with no shift of the boundary

The particle is at distance `r` from a pin. Its allowed offsets in
a length-`L` window form a block `p,...,p+m-1`. Each window permits
a uniform move to any of its sites. The estimate pays for these moves
using the full vacuum reward on the `m` allowed offsets and only half
the vacuum reward on each remaining offset.
-/

@[expose] public section

noncomputable section

open Real Finset

namespace IntervalDispersion

variable {L m : ℕ} {t p r : ℝ}

/-- Squared normalized Fourier sum at half the lowest ring momentum. -/
def uniformWeight (N L : ℕ) : ℝ :=
  sin (π / N * L / 2) ^ 2 / ((L : ℝ) ^ 2 * sin (π / N / 2) ^ 2)

/-- Ratio of the mean sine after a uniform move to the initial value. -/
def sineRatio (L : ℕ) (t r i : ℝ) : ℝ :=
  (∑ j : Fin L, sin (t * (r - i + j.val))) / (L * sin (t * r))

private theorem sum_sine (n : ℕ) (t b : ℝ) :
    sin (t / 2) * ∑ i : Fin n, sin (t * i.val + b) =
      sin (n * t / 2) * sin ((n - 1) * t / 2 + b) := by
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ sin (t * i + b)) n]
  exact sin_mul_sum_sin n t b

/-- Sum over the allowed offsets and destinations. -/
theorem sum_sine_block (L m : ℕ) (t r p : ℝ) :
    sin (t / 2) ^ 2 *
      (∑ i : Fin m, ∑ j : Fin L, sin (t * (r - (p + i.val) + j.val))) =
    sin (t * L / 2) * sin (t * m / 2) *
      sin (t * (r - p) + (t * L / 2 - t * m / 2)) := by
  have he (i : Fin m) (j : Fin L) :
      t * (r - (p + i.val) + j.val) = t * j.val + t * (r - (p + i.val)) := by ring
  rw [sq, mul_assoc, Finset.mul_sum (s := univ (α := Fin m))]
  simp_rw [he, sum_sine, show ∀ i : Fin m, ((L : ℝ) - 1) * t / 2 + t * (r - (p + i.val)) =
    -t * i.val + (((L : ℝ) - 1) * t / 2 + t * (r - p)) from fun _ ↦ by ring, ← Finset.mul_sum]
  rw [mul_left_comm, show sin (t / 2) = -sin (-t / 2) by rw [neg_div, sin_neg, neg_neg],
    neg_mul, sum_sine, show (m : ℝ) * -t / 2 = -(t * m / 2) by ring, sin_neg,
    show ((m : ℝ) - 1) * -t / 2 + (((L : ℝ) - 1) * t / 2 + t * (r - p)) =
      t * (r - p) + (t * L / 2 - t * m / 2) by ring, mul_comm (L : ℝ) t]
  ring

variable {N : ℕ}

theorem uniformWeight_nonneg (N L : ℕ) : 0 ≤ uniformWeight N L := by
  unfold uniformWeight
  positivity

/-- Sharp block estimate for the mean changes under all possible
moves around a particle at distance `r` from a fixed pin. -/
theorem sum_sineRatio_le (hm : 0 < m) (hp : 0 ≤ p) (hl : p + m ≤ L)
    (hr : m ≤ r - p) (hn : r - p + L ≤ N) :
    ∑ i : Fin m, sineRatio L (π / N) r (p + i.val) ≤
      ((L : ℝ) + m) * uniformWeight N L / 2 := by
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hL : 0 < (L : ℝ) := by linarith
  have hN : 0 < (N : ℝ) := by linarith
  let t := π / (N : ℝ)
  have ht : 0 < t := by unfold t; positivity
  have he : t * N = π := div_mul_cancel₀ _ hN.ne'
  have h₁ := mul_le_mul_of_nonneg_left hl ht.le
  have h₂ := mul_le_mul_of_nonneg_left hr ht.le
  have h₃ := mul_le_mul_of_nonneg_left hn ht.le
  have h₄ := mul_nonneg ht.le hp
  have h₅ := mul_pos ht hm'
  have hz : 0 < sin (t * r) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hw : 0 < sin (t / 2) := by
    have hu : 1 ≤ (N : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.cast_ne_zero.mp hN.ne')
    exact sin_pos_of_pos_of_lt_pi (by positivity)
      (by linarith [mul_le_mul_of_nonneg_left hu ht.le])
  have hs : 0 ≤ sin (t * L / 2) :=
    sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith)
  have ha := sin_arc_le (a := t * L / 2) (b := t * m / 2) (u := t * (r - p)) (v := t * r)
    (by positivity) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  have hb : 2 * L * sin (t * m / 2) * sin (t * (r - p) + (t * L / 2 - t * m / 2)) ≤
      ((L : ℝ) + m) * sin (t * L / 2) * sin (t * r) := by
    apply le_of_mul_le_mul_left _ ht
    linarith only [ha]
  unfold sineRatio uniformWeight
  rw [← Finset.sum_div]
  change (∑ i : Fin m, ∑ j : Fin L, sin (t * (r - (p + i.val) + j.val))) / (L * sin (t * r))
    ≤ ((L : ℝ) + m) * (sin (t * L / 2) ^ 2 / ((L : ℝ) ^ 2 * sin (t / 2) ^ 2)) / 2
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hb hs,
    congrArg (fun x ↦ (L : ℝ) * x) (sum_sine_block L m t r p)]

end IntervalDispersion
