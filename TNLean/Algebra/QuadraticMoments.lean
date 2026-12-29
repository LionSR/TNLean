/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.Algebra.QuadraticTrial

/-!
# Moments for the weighted quadratic trial

Only the constant and centered quadratic directions survive when the
rows are weighted by their means. Their norms and their contribution
to the boundary mass are elementary polynomials.
-/

@[expose] public section

noncomputable section

open Real Finset

namespace IntervalTrial

variable {N d L : ℕ}

open IntervalDispersion

/-- Sum of the exterior weights. -/
def totalMean (L d : ℕ) : ℝ := d * center L d

/-- Squared norm of the exterior weights. -/
def meanEnergy (L d : ℕ) : ℝ := d * (center L d ^ 2 + squareVariance d)

theorem sum_rowMean (L d : ℕ) : ∑ i : Fin d, rowMean L i = totalMean L d := by
  simp [rowMean, sum_add_distrib, sum_deviation, totalMean]

theorem sum_sq_rowMean (L d : ℕ) :
    ∑ i : Fin d, rowMean L i ^ 2 = meanEnergy L d := by
  simpa [rowMean, meanEnergy] using sum_sq_quadratic d (center L d) 1 0

theorem sum_rowMean_coord (L d : ℕ) : ∑ i : Fin d, rowMean L i * coord i = 0 := by
  simp [rowMean, add_mul, sum_add_distrib, ← mul_sum, sum_coord, sum_deviation_coord]

theorem mix_parabola (j : Fin L) :
    mix L (parabola (L + d)) (rowMean L (d := d)) j =
      meanEnergy L d + totalMean L d * deviation j := by
  have he (i : Fin d) :
      rowMean L i * row L d (parabola (L + d)) i j =
        rowMean L i ^ 2 + rowMean L i * deviation j +
          (rowMean L i * coord i) * (-2 * coord j) := by
    rw [row_parabola]
    ring
  simp only [mix, he, sum_add_distrib, ← sum_mul, sum_sq_rowMean, sum_rowMean_coord,
    sum_rowMean, zero_mul, add_zero]

theorem sum_mix_parabola (L d : ℕ) :
    ∑ j, mix L (parabola (L + d)) (rowMean L (d := d)) j = L * meanEnergy L d := by
  simp [mix_parabola, sum_add_distrib, ← mul_sum, sum_deviation]

theorem sum_sq_mix_parabola (L d : ℕ) :
    ∑ j, mix L (parabola (L + d)) (rowMean L (d := d)) j ^ 2 =
      L * (meanEnergy L d ^ 2 + totalMean L d ^ 2 * squareVariance L) := by
  simpa [mix_parabola] using sum_sq_quadratic L (meanEnergy L d) (totalMean L d) 0

theorem sum_sq_row_parabola (L d : ℕ) :
    ∑ i, ∑ j, row L d (parabola (L + d)) i j ^ 2 =
      L * (meanEnergy L d + d * (4 * variance d * variance L + squareVariance L)) := by
  have he (i : Fin d) :
      ∑ j, row L d (parabola (L + d)) i j ^ 2 =
        L * (rowMean L i ^ 2 + squareVariance L + 4 * variance L * coord i ^ 2) := by
    simp_rw [row_parabola]
    have h := sum_sq_quadratic L (rowMean L i) 1 (-2 * coord i)
    simp only [one_mul] at h
    rw [h]
    ring
  simp only [he, ← mul_sum, sum_add_distrib, sum_sq_rowMean, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, sum_sq_coord]
  ring

theorem mass_parabola (L d : ℕ) :
    mass L d (parabola (L + d)) =
      L * (((L : ℝ) + d) * (((L : ℝ) + d) ^ 4 - 1) / 30) +
      L * (meanEnergy L d + d * (4 * variance d * variance L + squareVariance L)) := by
  rw [mass, sum_sq_parabola, sum_sq_row_parabola, Nat.cast_add]

end IntervalTrial
