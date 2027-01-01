/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Projection.Slices
import QICLean.Analysis.TraceNorm.SubnormalizedPureStateError
import QICLean.Analysis.TraceNorm.RectangularTraceNormAlgebra

/-!
# Norm and weight of a labelled marginal

A vector error propagates to each marginal at twice the cost, uniformly
in the size of the environment. Equality of sums of equally many
marginals also identifies the squared norms of the kets.
-/

@[expose] public section

open ManyBody Matrix
open TNLean.PEPS.Approximation.Periodic
open scoped ComplexConjugate

namespace TNLean.PEPS.Approximation.Projection

variable {V U W T : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]
  [Fintype W] [Fintype T] {q : ℕ}

theorem marginal_smul (w : W ↪ V) (c : ℂ) (ψ : Ket V q) :
    marginal w (c • ψ) = (‖c‖ ^ 2 : ℝ) • marginal w ψ := by
  classical
  apply Matrix.ext_iff_trace_mul_right.mpr
  intro K
  rw [Matrix.smul_mul, trace_smul, trace_marginal_mul, trace_marginal_mul, map_smul,
    inner_smul_left, inner_smul_right, ← mul_assoc, mul_comm (conj c), Complex.mul_conj,
    Complex.normSq_eq_norm_sq, Complex.real_smul]

theorem marginal_zero (w : W ↪ V) : marginal (q := q) w 0 = 0 := by
  ext
  simp [marginal, regionState_eq_cutMatrix_mul_conjTranspose]

theorem traceNorm_marginal_sub [DecidableEq W] (w : W ↪ V) {ψ Ω : Ket V q}
    (hψ : ‖ψ‖ = 1) (hΩ : ‖Ω‖ = 1) :
    traceNorm (marginal w ψ - marginal w Ω) ≤ 2 * ‖ψ - Ω‖ := by
  let R := Finset.univ.map w
  let f := windowConfigEquiv (X := Qudits V q) w
  have h := traceNorm_partialTraceRight_pure_density_sub_le_two (cutVector R ψ)
    (cutVector R Ω) ((norm_cutVector R ψ).trans hψ).le ((norm_cutVector R Ω).trans hΩ).le
  rw [show cutVector R ψ - cutVector R Ω = cutVector R (ψ - Ω) from rfl] at h
  refine (traceNorm_reindex f.symm f.symm (regionState ψ R - regionState Ω R)).le.trans
    (h.trans ?_)
  exact (congrArg (2 * ·) (norm_cutVector R (ψ - Ω))).le

theorem norm_eq_of_marginal_sum [Nonempty T] (w : T → W ↪ V) (u : T → W ↪ U)
    {ψ : Ket V q} {Ω : Ket U q} (h : ∑ t, marginal (w t) ψ = ∑ t, marginal (u t) Ω) :
    ‖ψ‖ = ‖Ω‖ := by
  classical
  have ht := congrArg Matrix.trace h
  simp only [trace_sum, marginal, trace_submatrix_equiv, trace_regionState, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] at ht
  have he := Complex.ofReal_injective (mul_left_cancel₀
    (show (Fintype.card T : ℂ) ≠ 0 by exact_mod_cast Fintype.card_ne_zero) ht)
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he

end TNLean.PEPS.Approximation.Projection
