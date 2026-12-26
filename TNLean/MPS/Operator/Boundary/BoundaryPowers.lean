/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Operator.Boundary.Boundary
public import TNLean.MPS.Operator.Product.DirectSum
import TNLean.MPS.Operator.Product.OperatorProduct
import QICLean.Algebra.Matrix.MatrixReindex

/-!
# Polynomials in periodic operators with one fixed boundary

Stacking realizes powers. Scalar coefficients are inserted only once
in the virtual trace of the direct sum, at all system sizes. See also
arXiv:1606.00608, Appendix on vertical blocking.
-/

@[expose] public section

open Matrix

namespace MPOTensor

variable {d D E : ℕ}

/-- A block-diagonal insertion adds the two closed operators with their
respective insertions. -/
theorem mpoWithBoundary_directSum (M : MPOTensor d D) (T : MPOTensor d E)
    (X : Matrix (Fin D) (Fin D) ℂ) (Y : Matrix (Fin E) (Fin E) ℂ) (N : ℕ) :
    mpoWithBoundary (directSum M T)
      ((fromBlocks X 0 0 Y).submatrix finSumFinEquiv.symm finSumFinEquiv.symm) N =
      mpoWithBoundary M X N + mpoWithBoundary T Y N := by
  ext i j
  simp only [mpoWithBoundary, Matrix.add_apply, evalWord_directSum,
    Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero,
    add_zero, zero_add, Matrix.trace_fromBlocks_submatrix_finSumFinEquiv]

/-- Every polynomial with zero constant term in one periodic MPO is an
MPO with a single fixed insertion. The bound counts all powers up to
the degree even when some coefficients vanish. -/
theorem exists_mpoWithBoundary_sum_powers (M : MPOTensor d D) (a : ℕ → ℂ) (r : ℕ) :
    ∃ (T : MPOTensor d (∑ j ∈ Finset.range r, D ^ (j + 1)))
      (X : Matrix (Fin (∑ j ∈ Finset.range r, D ^ (j + 1)))
        (Fin (∑ j ∈ Finset.range r, D ^ (j + 1))) ℂ),
      ∀ N, mpoWithBoundary T X N =
        ∑ j ∈ Finset.range r, a j • (mpo M N) ^ (j + 1) := by
  induction r with
  | zero =>
    rw [Finset.range_zero, Finset.sum_empty]
    refine ⟨fun _ ↦ 0, 0, fun N ↦ ?_⟩
    ext i j
    simp [mpoWithBoundary, Matrix.trace]
  | succ r ih =>
    obtain ⟨T, X, h⟩ := ih
    rw [Finset.sum_range_succ]
    refine ⟨directSum T (stackedTensor M (r + 1)),
      (fromBlocks X 0 0 (a r • (1 : Matrix (Fin (D ^ (r + 1))) _ ℂ))).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm, fun N ↦ ?_⟩
    rw [mpoWithBoundary_directSum, h, Finset.sum_range_succ, ← mpo_stackedTensor]
    congr 1
    ext i j
    simp [mpoWithBoundary, mpo_apply, mpoMatrixEntry]

end MPOTensor
