/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.MPU.Symmetry.TimeReversal.TimeReversalSignIntrinsic
public import TNLean.MPS.CanonicalForm.SimpleMPU.DoubleLayerContraction
public import QICLean.Algebra.Kronecker.MaximallyEntangled
import TNLean.Tactic.MatrixReciprocalSmul

/-!
# A twisted-transfer expression for the intrinsic blocked trace

The normalized physical diagonal of the actual product tensor `mulTensor U U`
has letters summed as `U i j ⊗ U j i`. Its powers, contracted with exchange
of the two bond factors, give the intrinsic time-reversal trace of every
physical block. This identity needs no symmetry, canonical form, supplied
standard form, or local certificate.

This is a prerequisite for intrinsic blocking parity, not the parity theorem
or the source's explicit blocked-gate construction. A virtual sign obtained
from even-family comparison is not identified with the first intrinsic sign.

Source: arXiv:1703.09188, `eq:sigma-from-trace` and
`prop:sigma1-and-sigma2-equal`, lines 1595--1610 and 1633--1733.
-/

@[expose] public section

open scoped Matrix Kronecker BigOperators

namespace MPOTensor

variable {α : Type*} [Fintype α] [DecidableEq α] {D : ℕ}

/-- The normalized physical diagonal of the actual square of an MPO tensor,
in product bond coordinates. This is the twisted transfer entering the
exchange-contracted blocked trace. Source: arXiv:1703.09188,
`eq:sigma-from-trace` and the blocking argument, lines 1595--1610 and 1633--1733. -/
noncomputable def timeReversalTwistedTransfer (U : MPTensor (α × α) (Fin D)) :
    Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ :=
  Matrix.reindex finProdFinEquiv.symm finProdFinEquiv.symm
    (normalizedDiagonal (mulTensor U U))

/-- Exchange against the actual two-site periodic operator contracts the
two opposite physical letters, with no assumptions on the tensor.
Source: arXiv:1703.09188, `eq:sigma-from-trace`, lines 1595--1610. -/
theorem timeReversalPeriodicTrace_eq_sum (U : MPTensor (α × α) (Fin D)) :
    timeReversalPeriodicTrace U =
      ∑ i : α, ∑ j : α, Matrix.trace (U (i, j) * U (j, i)) := by
  have hentry (i j : α) :
      ((pairSwapMatrix : Matrix (α × α) (α × α) ℂ) *
        Matrix.reindex (finTwoArrowEquiv α) (finTwoArrowEquiv α)
          (mpo U 2)) (i, j) (i, j) = Matrix.trace (U (j, i) * U (i, j)) := by
    rw [pairSwapMatrix_mul_apply]
    simp [Matrix.reindex_apply, finTwoArrowEquiv, mpoMatrixEntry,
      List.ofFn_succ, List.ofFn_zero, evalWord]
  change (∑ x : α × α, _) = _
  simp only [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    (hentry i j).trans (Matrix.trace_mul_comm (U (j, i)) (U (i, j)))

/-- The intrinsic periodic trace of a physical block is the sum of the
oppositely contracted pairs of actual open words. The two words have exactly
the blocking length, not a further multiple of it.
Source: arXiv:1703.09188, `eq:sigma-from-trace` and blocking discussion,
lines 1595--1610 and 1633--1733. -/
theorem timeReversalPeriodicTrace_blockOp (U : MPTensor (α × α) (Fin D)) (k : ℕ) :
    timeReversalPeriodicTrace (U.blockOp k) =
      ∑ σ : Fin k → α, ∑ τ : Fin k → α,
        Matrix.trace (evalWord U (List.ofFn σ) (List.ofFn τ) *
          evalWord U (List.ofFn τ) (List.ofFn σ)) := by
  rw [timeReversalPeriodicTrace_eq_sum]
  simp only [blockOp_apply_eq_evalWord]

/-- Powers of the actual twisted transfer are normalized sums of opposite
open-word Kronecker products. This uses the product-tensor word contraction,
with no prescribed spectral multiplier or source-factor premise.
Source: arXiv:1703.09188, blocking argument, lines 1633--1733. -/
theorem timeReversalTwistedTransfer_pow_eq_sum_evalWord
    (U : MPTensor (α × α) (Fin D)) (k : ℕ) :
    timeReversalTwistedTransfer U ^ k = ((Fintype.card α : ℂ)⁻¹) ^ k •
      ∑ σ : Fin k → α, ∑ τ : Fin k → α,
        evalWord U (List.ofFn σ) (List.ofFn τ) ⊗ₖ
          evalWord U (List.ofFn τ) (List.ofFn σ) := by
  classical
  let R := Matrix.reindexAlgEquiv ℂ ℂ (finProdFinEquiv (m := D) (n := D)).symm
  have hR (M : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ) :
      R (M.submatrix finProdFinEquiv.symm finProdFinEquiv.symm) = M := by
    ext i j
    simp [R, Matrix.reindex_apply]
  change R (normalizedDiagonal (mulTensor U U)) ^ k = _
  rw [← map_pow, normalizedDiagonal_pow_eq_sum_evalWord]
  simp only [map_smul, map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro σ _
  rw [evalWord_mulTensor, hR]

/-- The actual twisted transfer commutes with exchange of its two bond
factors. Exchanging them simply exchanges the two physical-word summation
variables. Source context: arXiv:1703.09188, `eq:sigma-from-trace` and the
blocking argument, lines 1595--1610 and 1633--1733. -/
theorem swapMatrix_commute_timeReversalTwistedTransfer (U : MPTensor (α × α) (Fin D)) :
    Commute (Matrix.swapMatrix D) (timeReversalTwistedTransfer U) := by
  classical
  have h := timeReversalTwistedTransfer_pow_eq_sum_evalWord U 1
  simp only [pow_one] at h
  change Matrix.swapMatrix D * timeReversalTwistedTransfer U =
    timeReversalTwistedTransfer U * Matrix.swapMatrix D
  simp only [h, Matrix.mul_smul, Matrix.smul_mul, Finset.mul_sum, Finset.sum_mul,
    Matrix.swapMatrix_mul_kronecker]
  exact congrArg _ Finset.sum_comm

/-- The intrinsic sign expression of every physical block is an actual
finite-dimensional twisted-transfer trace. No canonical or time-reversal
assumption is needed for this identity, including at blocking length zero.
It does not by itself identify a virtual sign or prove blocking parity.

Source: arXiv:1703.09188, `eq:sigma-from-trace` and
`prop:sigma1-and-sigma2-equal`, lines 1595--1610 and 1633--1733. -/
theorem intrinsicTimeReversalSign_blockOp_eq_twistedTransfer_trace
    (U : MPTensor (α × α) (Fin D)) (k : ℕ) :
    intrinsicTimeReversalSign (U.blockOp k) =
      Matrix.trace (Matrix.swapMatrix D * timeReversalTwistedTransfer U ^ k) := by
  classical
  rw [intrinsicTimeReversalSign, timeReversalPeriodicTrace_blockOp,
    Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, ← inv_pow,
    timeReversalTwistedTransfer_pow_eq_sum_evalWord,
    Matrix.mul_smul, Matrix.trace_smul]
  simp only [Finset.mul_sum, Matrix.trace_sum,
    Matrix.trace_swapMatrix_mul_kronecker, smul_eq_mul]

end MPOTensor
