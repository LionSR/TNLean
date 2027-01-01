/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Empirical.Loss
public import QICLean.Entropy.VonNeumann.SpectralTail
import QICLean.Analysis.TraceNorm.WeightedRectangular
import QICLean.Analysis.TraceNorm.RectangularTraceNorm
import QICLean.Analysis.TraceNorm.RectangularTraceNormAlgebra
import QICLean.Analysis.Projection.PosSemidefSupport

/-!
# A lower bound on the mass available for column selection

A trace-norm approximant of a mixed state can have exponentially
small Hilbert–Schmidt norm. Its entropy budget still gives a
dimension-independent lower bound. No sign or Hermiticity condition
on the approximating matrix is used.
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace TNLean.PEPS.Approximation.Empirical

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {ρ M σ : Matrix ι ι ℂ} {L : List (Matrix ι ι ℂ)} {H b V : ℝ} {d : ℕ}

/-- Entropy bounds the effective rank even for an arbitrary nearby operator. -/
theorem weight_of_entropy (hρ : ρ.PosSemidef) (hu : ρ.trace = 1) (hH : 0 < H)
    (he : vonNeumannEntropy ρ hρ.isHermitian ≤ H) (hM : traceNorm (M - ρ) ≤ 1 / 4) :
    1 ≤ 4 * Real.exp (4 * H) * frobeniusNormSq M := by
  let P := spectralProjectionGE ρ (Real.exp (-4 * H))
  have hp : IsStarProjection P := hρ.isHermitian.isStarProjection_spectralProjectionGE _
  have ha : P.IsHermitian := hp.isSelfAdjoint.isHermitian
  have hi : P * P = P := hp.isIdempotentElem
  obtain ⟨hr, ht⟩ := hρ.spectralProjectionGE_exp_entropy_bounds hu hH
    (show (0 : ℝ) < 4 by norm_num) he
  change ((1 - P) * ρ).trace.re ≤ 1 / 4 at ht
  rw [sub_mul, one_mul, trace_sub, hu, Complex.sub_re, Complex.one_re] at ht
  have hc : ‖(P * (M - ρ)).trace‖ ≤ 1 / 4 := by
    rw [trace_mul_comm]
    exact (norm_trace_mul_le_l2_opNorm_mul_traceNorm _ _).trans
      ((mul_le_of_le_one_left (traceNorm_nonneg _) hp.norm_le).trans hM)
  have hl : 1 / 2 ≤ ‖(P * M).trace‖ := by
    refine le_trans ?_ (Complex.re_le_norm _)
    have h := (abs_le.mp ((Complex.abs_re_le_norm _).trans hc)).1
    rw [mul_sub, trace_sub, Complex.sub_re] at h
    linarith
  have hf : frobeniusNormSq P ≤ Real.exp (4 * H) := by
    rw [frobeniusNormSq_eq_re_trace_mul_conjTranspose, ha.eq, hi,
      ← ha.rank_eq_trace_re_of_idem hi]
    exact hr
  have hs := norm_trace_conjTranspose_mul_sq_le_frobeniusNormSq P M
  rw [ha.eq] at hs
  have hk := (pow_le_pow_left₀ (by norm_num) hl 2).trans
    (hs.trans (mul_le_mul_of_nonneg_right hf (frobeniusNormSq_nonneg _)))
  linarith

/-- Small reference variance and small input error imply sufficient
weight survives all filters, even for a nonpositive input. -/
theorem Tests.weight (h : Tests L b) (hρ : ρ.PosSemidef) (hu : ρ.trace = 1) (hH : 0 < H)
    (he : vonNeumannEntropy ρ hρ.isHermitian ≤ H) (hσ : traceNorm (σ - ρ) ≤ 1 / 8)
    (hv : ∀ A ∈ L, (A ^ 2 * ρ).trace.re ≤ V) (hd : L.length * √(d * V) ≤ 1 / 8) :
    1 ≤ 4 * Real.exp (4 * H) * frobeniusNormSq (batch L d * σ) := by
  refine weight_of_entropy hρ hu hH he ?_
  refine (traceNorm_sub_le _ (batch L d * ρ) _).trans ?_
  rw [← mul_sub]
  exact (add_le_add ((traceNorm_left (h.contract d) _).trans hσ)
    ((h.loss hρ hu hv d).trans hd)).trans (by norm_num)

end TNLean.PEPS.Approximation.Empirical
