/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Empirical.EntropyWeight
public import TNLean.PEPS.Approximation.Empirical.Columns
import QICLean.Analysis.TraceNorm.ColumnSelection
import QICLean.Analysis.TraceNorm.RectangularTraceNorm
import QICLean.Analysis.TraceNorm.RectangularTraceNormAlgebra

/-!
# Turning an absolute tail error into a relative column estimate

Count the residual of every test with its multiplicity. Use the
entropy estimate only once when converting the sum of those errors
to a bound relative to the total surviving squared norm.
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace TNLean.PEPS.Approximation.Empirical

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {ρ M σ A : Matrix ι ι ℂ} {L : List (Matrix ι ι ℂ)} {H b r t : ℝ} {d : ℕ}

theorem input_bound (hρ : ρ.PosSemidef) (hu : ρ.trace = 1)
    (hσ : traceNorm (σ - ρ) ≤ 1 / 8) : frobeniusNormSq σ ≤ 4 := by
  have hl : traceNorm σ ≤ 2 := by
    have h := traceNorm_add_le (σ - ρ) ρ
    rw [sub_add_cancel, traceNorm_eq_re_trace_of_posSemidef hρ, hu, Complex.one_re] at h
    linarith
  rw [frobeniusNormSq_eq_sum_norm_sq, Finset.sum_comm]
  exact (sum_norm_sq_le_traceNorm_sq σ).trans
    ((pow_le_pow_left₀ (traceNorm_nonneg _) hl 2).trans (by norm_num))

theorem weight_mul (h : ‖A‖ ≤ t) (X : Matrix ι ι ℂ) :
    frobeniusNormSq (A * X) ≤ t ^ 2 * frobeniusNormSq X := by
  rw [← mass, ← mass X, Finset.mul_sum]
  refine Finset.sum_le_sum fun z _ ↦ ?_
  rw [← mul_pow, column, toEuclideanLin_mul_apply]
  exact pow_le_pow_left₀ (norm_nonneg _) ((norm_toEuclideanLin_apply_le _ _).trans
    (mul_le_mul_of_nonneg_right h (norm_nonneg _))) _

theorem Tests.residual_sum (h : Tests L b) (hs : L.length * (d * (2 * b)) ≤ r)
    (hin : frobeniusNormSq σ ≤ 4)
    (hw : 1 ≤ 4 * Real.exp (4 * H) * frobeniusNormSq (batch L d * σ))
    (ht : 16 * L.length * Real.exp (4 * H) * Real.exp (d * -(r ^ 2)) ^ 2 ≤ r ^ 2) :
    ∑ j : Fin L.length, frobeniusNormSq (tail (L.get j) (r + r) * (batch L d * σ)) ≤
      r ^ 2 * frobeniusNormSq (batch L d * σ) := by
  calc
    _ ≤ ∑ _ : Fin L.length, Real.exp (d * -(r ^ 2)) ^ 2 * 4 := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [← Matrix.mul_assoc]
      exact (weight_mul (h.tail_bound (List.get_mem L j) hs) σ).trans
        (mul_le_mul_of_nonneg_left hin (sq_nonneg _))
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hz := frobeniusNormSq_nonneg (batch L d * σ)
      refine le_trans ?_ (mul_le_mul_of_nonneg_right ht hz)
      refine (le_mul_of_one_le_right (by positivity) hw).trans (le_of_eq ?_)
      ring

theorem action_of_tail (ha : A.IsHermitian) (hn : ‖A‖ ≤ 1) (hr : 0 ≤ r)
    {v : EuclideanSpace ℂ ι} (ht : ‖toEuclideanLin (tail A (r + r)) v‖ ≤ r * ‖v‖) :
    ‖toEuclideanLin A v‖ ≤ 3 * r * ‖v‖ := by
  have h := norm_toEuclideanLin_apply_le (A - A * tail A (r + r)) v
  rw [map_sub, LinearMap.sub_apply, toEuclideanLin_mul_apply] at h
  have h₁ := h.trans (mul_le_mul_of_nonneg_right (norm_body ha (add_nonneg hr hr)) (norm_nonneg _))
  have h₂ := (norm_toEuclideanLin_apply_le_of_norm_le_one hn _).trans ht
  exact (norm_le_norm_sub_add _ _).trans ((add_le_add h₁ h₂).trans (le_of_eq (by ring)))

end TNLean.PEPS.Approximation.Empirical
