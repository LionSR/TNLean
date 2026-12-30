/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.Algebra.QuadraticMoments

/-!
# Positivity for the intermediate interval trial

For `L/2 ≤ d ≤ 4L` the parabolic profile passes the sharper test
with quotient `(L²-36/25)/((L+d)²-36/25+d²/25)`. On the main
region translate to the positive orthant. The determinant has positive
constant coefficient and no negative coefficient.
-/

@[expose] public section

noncomputable section

open Real Finset

namespace IntervalTrial

variable {N d L : ℕ}

open IntervalDispersion

/-- The determinant inequality for a parabolic profile. -/
theorem parabola_determinant (hl : 2 ≤ L) (hd : L ≤ 2 * d) (hu : d ≤ 4 * L) :
    let p := (L : ℝ) ^ 2 - 36 / 25
    let s := ((L : ℝ) + d) ^ 2 - 36 / 25 + (d : ℝ) ^ 2 / 25
    (s - p) * (2 * s * L * totalMean L d ^ 2 * squareVariance L +
      p * mass L d (parabola (L + d)) * meanEnergy L d) <
      2 * L * p * s * meanEnergy L d ^ 2 := by
  have hl' : 2 ≤ (L : ℝ) := by exact_mod_cast hl
  have hd' : (L : ℝ) ≤ 2 * d := by exact_mod_cast hd
  intro p s
  rw [mass_parabola, ← sub_pos]
  unfold p s totalMean meanEnergy center variance squareVariance
  by_cases hb : 8 * L < d + 15
  · have hl₁ : L ≤ 3 := by omega
    interval_cases L
    · have : 2 ≤ d := by omega
      interval_cases d <;> norm_num
    have : 10 ≤ d := by omega
    interval_cases d <;> norm_num
  have hu' : (d : ℝ) + 15 ≤ 8 * L := by exact_mod_cast le_of_not_gt hb
  generalize (L : ℝ) = l at *
  generalize (d : ℝ) = m at *
  obtain ⟨x, y, hx, hy, rfl, rfl⟩ : ∃ x y : ℝ, 0 ≤ x ∧ 0 ≤ y ∧
      l = 2 + 2 * x + y ∧ m = 1 + x + 8 * y :=
    ⟨(8 * l - m - 15) / 15, (2 * m - l) / 15, by linarith, by linarith, by ring, by ring⟩
  ring_nf
  positivity

theorem sum_sq_rowMean_pos (hl : 2 ≤ L) (hd : 0 < d) :
    0 < ∑ i : Fin d, rowMean L i ^ 2 := by
  have hl' : 2 ≤ (L : ℝ) := by exact_mod_cast hl
  have hd' : 1 ≤ (d : ℝ) := by exact_mod_cast hd
  refine sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨⟨0, hd⟩, mem_univ _, pow_pos ?_ 2⟩
  unfold rowMean center deviation variance coord
  simp only [Nat.cast_zero]
  nlinarith only [hd', mul_le_mul hl' hd' (by norm_num) (by linarith), sq_nonneg (L : ℝ)]

/-- Quantitative test between one fifth and two thirds of the ring. -/
theorem parabola_passes (hl : 2 ≤ L) (hd : L ≤ 2 * d) (hu : d ≤ 4 * L) :
    Passes L d (parabola (L + d)) (rowMean L) ((L : ℝ) ^ 2 - 36 / 25)
      (((L : ℝ) + d) ^ 2 - 36 / 25 + (d : ℝ) ^ 2 / 25) := by
  have hv : 0 < parabola (L + d) 1 := by
    have hn : 2 ≤ ((L + d : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ L + d by omega)
    rw [parabola, Nat.cast_one, one_mul]
    linarith
  have hd' : 0 < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hl' : 2 ≤ (L : ℝ) := by exact_mod_cast hl
  refine ⟨by nlinarith, by nlinarith, sum_sq_rowMean_pos hl (by omega),
    mass_pos (by omega) (by omega) hv, ?_⟩
  rw [sum_sq_rowMean, sum_mix_parabola, sum_sq_mix_parabola]
  have ht := parabola_determinant hl hd hu
  have hp : 0 < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  linarith only [mul_lt_mul_of_pos_left ht hp]

end IntervalTrial
