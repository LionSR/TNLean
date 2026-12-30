/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.Algebra.IntervalTrial
public import TNLean.Algebra.IntervalDispersion

/-!
# Quadratic trial with a variable weight on exterior sites

A parabola on the relative coordinate gives a symmetric profile.
On restricting to an interval, its constant, linear and centered
quadratic terms are orthogonal. Use the mean of each row as its
weight in the comparison.
-/

@[expose] public section

noncomputable section

open Real Finset

namespace IntervalTrial

variable {N d L : ℕ}

open IntervalDispersion

/-- Variance of the squared centered coordinate. -/
def squareVariance (L : ℕ) : ℝ :=
  ((L : ℝ) ^ 2 - 1) * ((L : ℝ) ^ 2 - 4) / 180

/-- The centered quadratic direction, positive near the midpoint. -/
def deviation (i : Fin L) : ℝ := variance L - coord i ^ 2

theorem sum_deviation (L : ℕ) : ∑ i : Fin L, deviation i = 0 := by
  simp [deviation, sum_sub_distrib, sum_sq_coord]

theorem sum_deviation_coord (L : ℕ) : ∑ i : Fin L, deviation i * coord i = 0 := by
  have h := Equiv.sum_comp (Fin.revPerm (n := L)) fun i ↦ deviation i * coord i
  simp only [Fin.revPerm_apply, deviation, coord_rev, neg_sq, mul_neg, sum_neg_distrib] at h
  unfold deviation
  linarith

theorem sum_sq_deviation (L : ℕ) :
    ∑ i : Fin L, deviation i ^ 2 = L * squareVariance L := by
  simp only [deviation, sub_sq, sum_sub_distrib, sum_add_distrib, ← mul_sum,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sum_sq_coord, ← pow_mul,
    show 2 * 2 = 4 by decide, sum_fourth_coord, rms_sq]
  unfold squareVariance variance
  ring

/-- Squared norm in an orthogonal basis of discrete quadratics. -/
theorem sum_sq_quadratic (L : ℕ) (a b c : ℝ) :
    ∑ i : Fin L, (a + b * deviation i + c * coord i) ^ 2 =
      L * (a ^ 2 + b ^ 2 * squareVariance L + c ^ 2 * variance L) := by
  have he (i : Fin L) : (a + b * deviation i + c * coord i) ^ 2 =
      a ^ 2 + b ^ 2 * deviation i ^ 2 + c ^ 2 * coord i ^ 2 +
        2 * a * b * deviation i + 2 * a * c * coord i +
        2 * b * c * (deviation i * coord i) := by ring
  simp only [he, sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, sum_deviation, sum_deviation_coord, sum_coord, sum_sq_coord, sum_sq_deviation]
  ring

/-- Quadratic distance profile, vanishing at both ends. -/
def parabola (N r : ℕ) : ℝ := r * ((N : ℝ) - r)

theorem parabola_symmetric (N : ℕ) : Symmetric N (parabola N) := by
  refine ⟨by simp [parabola], fun i hi ↦ ?_⟩
  rw [parabola, parabola, Nat.cast_sub hi]
  ring

theorem sum_sq_parabola (N : ℕ) :
    ∑ i : Fin N, parabola N i.val ^ 2 = N * ((N : ℝ) ^ 4 - 1) / 30 := by
  have he (i : Fin N) : parabola N i.val =
      2 * variance N + 1 * deviation i + 1 * coord i := by
    unfold parabola deviation coord variance
    ring
  simp_rw [he, sum_sq_quadratic]
  unfold variance squareVariance
  ring

/-- Mean entry of the rectangular array. -/
def center (L d : ℕ) : ℝ := ((L : ℝ) + d) ^ 2 / 4 - variance L - variance d

/-- Mean of the row associated to each exterior position. -/
def rowMean (L : ℕ) (i : Fin d) : ℝ := center L d + deviation i

theorem row_parabola (i : Fin d) (j : Fin L) :
    row L d (parabola (L + d)) i j =
      rowMean L i + deviation j + (-2 * coord i) * coord j := by
  unfold row parabola rowMean center deviation coord
  push_cast
  ring

end IntervalTrial
