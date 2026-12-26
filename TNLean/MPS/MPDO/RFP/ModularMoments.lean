/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.MPDO.RFP.ReversibleWeights
import QICLean.Analysis.TraceInequality.MatrixTraceInequalities
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Positive moments of the modular ratios

For a Hermitian state in a reference eigenbasis, the quadratic moment of
the modular action is a positive sum of powers of the eigenvalue ratios.
Recovery bounds the moment for any fixed power. A bound independent of
the power forces commutation.

See `docs/new-results/exact-mpdo-rfp-markov-gibbs.tex`, Step 5.
-/

@[expose] public section

open Matrix
open scoped Matrix ComplexOrder

namespace MPOTensor

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- The moment of order `q` for the eigenvalue ratios of a faithful
reference, with the squared matrix entries of the state as weights. -/
noncomputable def modularMoment (G X : Matrix ι ι ℂ) (q : ℕ) : ℂ :=
  trace (G ^ q * X * (G⁻¹) ^ q * X)

private theorem norm_modularMoment {g : ι → ℝ} (hg : ∀ i, 0 < g i)
    {X : Matrix ι ι ℂ} (hx : X.IsHermitian) (q : ℕ) :
    ‖modularMoment (diagonal fun i ↦ (g i : ℂ)) X q‖ =
      ∑ i, ∑ j, (g i / g j) ^ q * ‖X i j‖ ^ 2 := by
  have hi : (diagonal fun i ↦ (g i : ℂ))⁻¹ = diagonal fun i ↦ (g i : ℂ)⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [diagonal_mul_diagonal]
    exact diagonal_eq_one.mpr (funext fun i ↦ mul_inv_cancel₀ (by exact_mod_cast (hg i).ne'))
  have he : modularMoment (diagonal fun i ↦ (g i : ℂ)) X q =
      ((∑ i, ∑ j, (g i / g j) ^ q * ‖X i j‖ ^ 2 : ℝ) : ℂ) := by
    rw [modularMoment, hi, diagonal_pow, diagonal_pow, Matrix.trace, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.diag_apply, Matrix.mul_apply, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, ← hx.apply j i, Complex.star_def,
      Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_div, ← Complex.normSq_eq_norm_sq,
      ← Complex.mul_conj, div_eq_mul_inv, mul_pow]
    simp only [Pi.pow_apply]
    ring
  rw [he, Complex.norm_real, Real.norm_of_nonneg]
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
    mul_nonneg (pow_nonneg (div_pos (hg i) (hg j)).le _) (sq_nonneg _)

/-- If every observed ratio is at most `L`, then the moment of a
normalized positive state is bounded by `L ^ q`. -/
theorem norm_modularMoment_le {g : ι → ℝ} (hg : ∀ i, 0 < g i)
    {X : Matrix ι ι ℂ} (hx : X.PosSemidef) (ht : X.trace = 1)
    {L : ℝ} (hl : 0 ≤ L) (hb : ∀ i j, X i j ≠ 0 → g i / g j ≤ L) (q : ℕ) :
    ‖modularMoment (diagonal fun i ↦ (g i : ℂ)) X q‖ ≤ L ^ q := by
  have hp : (∑ i, ∑ j, ‖X i j‖ ^ 2) ≤ 1 := by
    have h0 := norm_modularMoment hg hx.isHermitian 0
    simp only [modularMoment, pow_zero, Matrix.mul_one, one_mul, ← sq] at h0
    rw [← h0]
    have hnn := (hx.pow 2).trace_nonneg
    have he := congrArg Complex.re (Complex.eq_coe_norm_of_nonneg hnn)
    rw [Complex.ofReal_re] at he
    rw [← he]
    simpa only [ht, Complex.one_re, one_pow] using hx.trace_sq_re_le_trace_re_sq
  rw [norm_modularMoment hg hx.isHermitian]
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hp (pow_nonneg hl q)).trans_eq (mul_one _))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  by_cases hn : X i j = 0
  · simp [hn]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (div_pos (hg i) (hg j)).le (hb i j hn) q) (sq_nonneg _)

/-- Uniform boundedness in the exponent rules out every off-diagonal
entry between distinct reference eigenspaces. -/
theorem commute_of_modularMoment_bounded {g : ι → ℝ} (hg : ∀ i, 0 < g i)
    {X : Matrix ι ι ℂ} (hx : X.IsHermitian) {C : ℝ}
    (hb : ∀ q : ℕ, ‖modularMoment (diagonal fun i ↦ (g i : ℂ)) X q‖ ≤ C) :
    Commute (diagonal fun i ↦ (g i : ℂ)) X := by
  have hle (i j : ι) (hn : X i j ≠ 0) : g i ≤ g j := by
    by_contra! hgt
    have hr := (one_lt_div (hg j)).mpr hgt
    have hpos := pow_pos (norm_pos_iff.mpr hn) 2
    obtain ⟨q, hq⟩ := pow_unbounded_of_one_lt (C / ‖X i j‖ ^ 2) hr
    have hq' := hb q
    rw [norm_modularMoment hg hx] at hq'
    have hnn (a b : ι) := mul_nonneg (pow_nonneg (div_pos (hg a) (hg b)).le q)
      (sq_nonneg ‖X a b‖)
    exact (not_lt.mpr hq') (((div_lt_iff₀ hpos).mp hq).trans_le
      ((Finset.single_le_sum (f := fun b ↦ (g i / g b) ^ q * ‖X i b‖ ^ 2)
        (fun b _ ↦ hnn i b) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ hnn a b)
          (Finset.mem_univ i))))
  rw [commute_iff_eq]
  ext i j
  rw [diagonal_mul, mul_diagonal]
  by_cases hn : X i j = 0
  · simp [hn]
  have hn' : X j i ≠ 0 := by rw [← hx.apply]; simpa using hn
  rw [le_antisymm (hle i j hn) (hle j i hn'), mul_comm]

end MPOTensor
