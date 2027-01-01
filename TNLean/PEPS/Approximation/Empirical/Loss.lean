/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Empirical.Batch
public import QICLean.Analysis.TraceNorm.GramDifference
import QICLean.Algebra.Matrix.MatrixAux
import QICLean.Analysis.TraceNorm.RectangularTraceNorm
import QICLean.Analysis.TraceNorm.RectangularTraceNormAlgebra
import QICLean.Analysis.TraceNorm.TraceNormAbs

/-!
# The success estimate on a mixed reference state

A filter multiplying the mixed state on the left costs at most
the square root of its loss in mean square. Summing these errors
only uses contractivity of the remaining filters.
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace TNLean.PEPS.Approximation.Empirical

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {X A ρ : Matrix ι ι ℂ} {L : List (Matrix ι ι ℂ)} {b V : ℝ}

theorem traceNorm_left (hX : ‖X‖ ≤ 1) (Y : Matrix ι ι ℂ) :
    traceNorm (X * Y) ≤ traceNorm Y := by
  simpa only [conjTranspose_one, mul_one] using
    traceNorm_mul_conjTranspose_le Y X (1 : Matrix ι ι ℂ) hX
      (CStarRing.norm_le_one_of_mem_unitary (one_mem _))

theorem traceNorm_action (hρ : ρ.PosSemidef) (hu : ρ.trace = 1) (hX : X.IsHermitian) :
    traceNorm (X * ρ) ≤ √((X ^ 2 * ρ).trace.re) := by
  let R := CFC.sqrt ρ
  have hR : R * Rᴴ = ρ := by
    rw [(nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)).isHermitian.eq]
    exact CFC.sqrt_mul_sqrt_self ρ hρ.nonneg
  have he : frobeniusNormSq (X * R) = (X ^ 2 * ρ).trace.re := by
    rw [frobeniusNormSq_eq_re_trace_mul_conjTranspose, conjTranspose_mul, hX.eq,
      ← Matrix.mul_assoc, Matrix.mul_assoc X R, hR, trace_mul_comm _ X, sq, Matrix.mul_assoc]
  have h := traceNorm_mul_conjTranspose_le_sqrt (X * R) R
  rwa [he, Matrix.mul_assoc, hR, frobeniusNormSq_eq_re_trace_mul_conjTranspose, hR,
    hu, Complex.one_re, Real.sqrt_one, mul_one] at h

/-- Only a second moment of the original test enters. -/
theorem attenuate_loss (hρ : ρ.PosSemidef) (hu : ρ.trace = 1) (hA : A.IsHermitian)
    (hn : ‖A‖ ≤ 1) (hv : (A ^ 2 * ρ).trace.re ≤ V) (d : ℕ) :
    traceNorm (attenuate A d * ρ - ρ) ≤ √(d * V) := by
  have hh : (1 - attenuate A d).IsHermitian := by
    rw [attenuate_eq hA]
    exact isHermitian_one.sub IsSelfAdjoint.cfc.isHermitian
  rw [traceNorm_sub_comm, ← show (1 - attenuate A d) * ρ = ρ - attenuate A d * ρ by
    rw [sub_mul, one_mul]]
  refine (traceNorm_action hρ hu hh).trans (Real.sqrt_le_sqrt ?_)
  have h := (nonneg_iff_posSemidef.mp (sub_nonneg.mpr
    (loss_le hA hn d))).trace_mul_nonneg hρ
  rw [sub_mul, smul_mul_assoc, trace_sub, trace_smul, sub_nonneg] at h
  exact (Complex.le_def.mp h).1.trans (by
    rw [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero]
    exact mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg _))

theorem Tests.loss (h : Tests L b) (hρ : ρ.PosSemidef) (hu : ρ.trace = 1)
    (hv : ∀ A ∈ L, (A ^ 2 * ρ).trace.re ≤ V) (d : ℕ) :
    traceNorm (batch L d * ρ - ρ) ≤ L.length * √(d * V) := by
  induction L with
  | nil => simp [batch, traceNorm_zero]
  | cons A L ih =>
    have hr : L ⊆ A :: L := List.subset_cons_of_subset _ (List.Subset.refl _)
    have hn := h.norm A List.mem_cons_self
    have ha := h.hermitian A List.mem_cons_self
    rw [batch_cons, List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    refine (traceNorm_sub_le _ (attenuate A d * ρ) _).trans (add_le_add ?_
      (attenuate_loss hρ hu ha hn (hv A List.mem_cons_self) d))
    rw [Matrix.mul_assoc, ← mul_sub]
    exact (traceNorm_left (norm_attenuate ha hn d) _).trans
      (ih (h.subset hr) fun B hb ↦ hv B (hr hb))

end TNLean.PEPS.Approximation.Empirical
