/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.Algebra.QuadraticMoments

/-!
# Positivity for the short-interval trial

Clear the scalar cubic test, then translate to the positive orthant
with variables `L-2` and `d-L/2`. The resulting polynomial has a
positive constant coefficient and no negative coefficient.
-/

@[expose] public section

noncomputable section

open Real Finset

namespace IntervalTrial

variable {N d L : ℕ}

open IntervalDispersion

/-- The determinant inequality for a parabolic profile. -/
theorem parabola_determinant (hl : 2 ≤ L) (hd : L ≤ 2 * d) :
    let n := (L : ℝ) + d
    (n ^ 2 - (L : ℝ) ^ 2) * (2 * n ^ 2 * totalMean L d ^ 2 * squareVariance L +
      L * mass L d (parabola (L + d)) * meanEnergy L d) <
      2 * (L : ℝ) ^ 2 * n ^ 2 * meanEnergy L d ^ 2 := by
  have hl' : 2 ≤ (L : ℝ) := by exact_mod_cast hl
  have hd' : (L : ℝ) ≤ 2 * d := by exact_mod_cast hd
  intro n
  rw [mass_parabola, ← sub_pos]
  unfold n totalMean meanEnergy center variance squareVariance
  generalize (L : ℝ) = l at *
  generalize (d : ℝ) = m at *
  obtain ⟨x, hx, rfl⟩ := exists_nonneg_add_of_le hl'
  obtain ⟨y, hy, rfl⟩ := exists_nonneg_add_of_le
    (show (2 + x) / 2 ≤ m by linarith)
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

/-- Every range up to two thirds of the ring passes the cubic test. -/
theorem parabola_passes (hl : 2 ≤ L) (hd : L ≤ 2 * d) :
    Passes L d (parabola (L + d)) (rowMean L) := by
  have hv : 0 < parabola (L + d) 1 := by
    have hn : 2 ≤ ((L + d : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ L + d by omega)
    rw [parabola, Nat.cast_one, one_mul]
    linarith
  refine ⟨sum_sq_rowMean_pos hl (by omega), mass_pos (by omega) (by omega) hv, ?_⟩
  rw [sum_sq_rowMean, sum_mix_parabola, sum_sq_mix_parabola]
  have ht := parabola_determinant hl hd
  have hp : 0 < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  linarith only [mul_lt_mul_of_pos_left ht (pow_pos hp 2)]

end IntervalTrial
