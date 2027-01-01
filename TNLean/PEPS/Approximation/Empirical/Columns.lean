/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Analysis.Norm.FrobeniusHilbert
public import QICLean.Analysis.Norm.MatrixToEuclidean
import Mathlib.Tactic.Linarith

/-!
# One column for a finite list of residual tests

Compare the sum of the squared Hilbert–Schmidt norms of the
residuals to that of the input. Then one nonzero column passes
all tests at the corresponding relative error. This uses only
the ambient computational basis.
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace TNLean.PEPS.Approximation.Empirical

variable {ι J : Type*} [Fintype ι] [DecidableEq ι] [Fintype J]
    {M : Matrix ι ι ℂ} {r : ℝ}

/-- The column of a matrix as a ket. -/
noncomputable def column (M : Matrix ι ι ℂ) (z : ι) :=
  toEuclideanLin M (EuclideanSpace.single z 1)

theorem mass (M : Matrix ι ι ℂ) :
    ∑ z, ‖column M z‖ ^ 2 = frobeniusNormSq M := by
  rw [frobeniusNormSq_eq_sum_norm_sq, Finset.sum_comm]
  simp only [column, EuclideanSpace.norm_sq_eq, toEuclideanLin_single_one_apply]

/-- A common outcome of a computational-basis measurement. The weight
can be arbitrarily small because the bound is relative to that weight. -/
theorem exists_slice {Z : Type*} [Fintype Z] (u : Z → EuclideanSpace ℂ ι)
    (X : J → Matrix ι ι ℂ) (hM : 0 < ∑ z, ‖u z‖ ^ 2) (hr : 0 ≤ r)
    (h : ∑ j, ∑ z, ‖toEuclideanLin (X j) (u z)‖ ^ 2 ≤ r ^ 2 * ∑ z, ‖u z‖ ^ 2) :
    ∃ z, u z ≠ 0 ∧ ∀ j, ‖toEuclideanLin (X j) (u z)‖ ≤ r * ‖u z‖ := by
  classical
  let f (z) (j) := ‖toEuclideanLin (X j) (u z)‖ ^ 2
  let s := Finset.univ.filter fun z ↦ u z ≠ 0
  have he : ∑ z ∈ s, ‖u z‖ ^ 2 = ∑ z, ‖u z‖ ^ 2 := by
    exact Finset.sum_filter_of_ne fun z _ hn he ↦ hn (by simp [he])
  have hsum : ∑ z ∈ s, ∑ j, f z j ≤ ∑ z ∈ s, (r * ‖u z‖) ^ 2 := by
    simp only [mul_pow, ← Finset.mul_sum, he]
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
      (fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) ?_
    rw [Finset.sum_comm]
    exact h
  obtain ⟨z, hz, hl⟩ := Finset.exists_le_of_sum_le
    (Finset.nonempty_of_sum_ne_zero (he ▸ hM.ne')) hsum
  refine ⟨z, (Finset.mem_filter.mp hz).2, fun j ↦ ?_⟩
  have ht : f z j ≤ (r * ‖u z‖) ^ 2 :=
    (Finset.single_le_sum (f := f z) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)).trans hl
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp ht

theorem exists_column (X : J → Matrix ι ι ℂ) (hM : 0 < frobeniusNormSq M) (hr : 0 ≤ r)
    (h : ∑ j, frobeniusNormSq (X j * M) ≤ r ^ 2 * frobeniusNormSq M) :
    ∃ z, column M z ≠ 0 ∧
      ∀ j, ‖toEuclideanLin (X j) (column M z)‖ ≤ r * ‖column M z‖ := by
  apply exists_slice (column M) X (by rwa [mass]) hr
  rw [mass]
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ ↦ ?_)) h
  simpa only [column, toEuclideanLin_mul_apply] using mass (X j * M)

end TNLean.PEPS.Approximation.Empirical
