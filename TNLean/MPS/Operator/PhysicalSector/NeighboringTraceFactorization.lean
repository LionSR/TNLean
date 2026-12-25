/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Operator.PhysicalSector.PhysicalSectorFactorization

/-!
# Rank-one trace factorization of the neighboring operators

This file states the additional hypotheses of Proposition C.7 of arXiv:1606.00608 on a
physical-sector factorization: the neighboring operators are positive semidefinite, and the matrix
of their traces has rank one with unit trace.

## References

* [Cirac--Perez-Garcia--Schuch--Verstraete 2017] arXiv:1606.00608, Appendix C.2, lines 1389--1403
-/

@[expose] public section

open scoped Matrix BigOperators ComplexOrder

namespace MPOTensor.PhysicalSectorFactorization

variable {d D : ℕ} {K : MPOTensor d D}

/-- Positivity and rank-one trace factorization of the neighboring operators
of a physical-sector factorization:
\[
  \eta_{k,h}\geq 0,\qquad
  \operatorname{tr}(\eta_{k,h})=a_kb_h,\qquad
  \sum_k a_kb_k=1.
\]

Together with `PhysicalSectorFactorization`, these are exactly the hypotheses
used in Proposition C.7.

Source: arXiv:1606.00608, Appendix C.2, lines 1389--1403. -/
structure NeighboringTraceFactorization (F : PhysicalSectorFactorization K) where
  /-- Every neighboring operator $\eta_{k,h}$ is positive semidefinite. -/
  neighboringOperator_pos : ∀ k h, (F.neighboringOperator k h).PosSemidef
  /-- The left factors in the rank-one trace matrix. -/
  a : Fin F.sectorCount → ℝ
  /-- The right factors in the rank-one trace matrix. -/
  b : Fin F.sectorCount → ℝ
  /-- The trace matrix has entries $\operatorname{tr}(\eta_{k,h})=a_kb_h$. -/
  trace_neighboringOperator : ∀ k h,
    (F.neighboringOperator k h).trace = ((a k * b h : ℝ) : ℂ)
  /-- The diagonal products satisfy $\sum_k a_kb_k=1$. -/
  sum_mul : ∑ k, a k * b k = 1

/-- The normalization `∑ k, a k * b k = 1` forces a nonzero bond dimension: over an empty
virtual index every neighboring operator is an empty sum. -/
theorem NeighboringTraceFactorization.bondDim_ne_zero {F : PhysicalSectorFactorization K}
    (h : F.NeighboringTraceFactorization) : D ≠ 0 := by
  rintro rfl
  refine one_ne_zero (h.sum_mul.symm.trans (Finset.sum_eq_zero fun k _ ↦ ?_))
  have hk := h.trace_neighboringOperator k k
  rw [Matrix.trace, Finset.sum_eq_zero fun x _ ↦ by simp] at hk
  exact_mod_cast hk.symm

end MPOTensor.PhysicalSectorFactorization
