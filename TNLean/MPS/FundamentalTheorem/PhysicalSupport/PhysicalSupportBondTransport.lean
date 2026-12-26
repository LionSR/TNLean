/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Operator.Simple.CommutingForm
import QICLean.Algebra.Kronecker.PiKroneckerProducts

/-!
# Tensor squares of one-site operators

On a chain of two sites, the sitewise matrix of a one-site operator is its Kronecker square in
configuration coordinates. For an isometry the tensor square has the tensor square of the range
projection as its range projection.

## References

* [Cirac--Perez-Garcia--Schuch--Verstraete 2017] arXiv:1606.00608,
  Appendix C.2, equations `PjKiPj` and `generateMPDO`, lines 1733--1770
-/

@[expose] public section

open scoped Matrix BigOperators ComplexOrder

namespace MPOTensor

variable {d e D : ℕ}

/-- On two sites, the sitewise matrix of a one-site operator is its Kronecker
square in configuration coordinates. -/
theorem piKronecker_two_eq_twoSiteSectorProjection
    (P : Matrix (Fin d) (Fin d) ℂ) :
    (Matrix.piKronecker fun _ : Fin 2 ↦ P) = twoSiteSectorProjection P := by
  ext s t
  simp [Matrix.piKronecker_apply, twoSiteSectorProjection,
    finTwoArrowEquiv, Matrix.reindex_apply]

/-- The sitewise tensor square of an isometry has the corresponding tensor
square of its range projection as its range projection. -/
theorem piKronecker_two_mul_conjTranspose
    (V : Matrix (Fin d) (Fin e) ℂ) :
    (Matrix.piKronecker fun _ : Fin 2 ↦ V) * (Matrix.piKronecker fun _ : Fin 2 ↦ V)ᴴ =
      twoSiteSectorProjection (V * Vᴴ) := by
  rw [Matrix.piKronecker_const_mul_conjTranspose,
    piKronecker_two_eq_twoSiteSectorProjection]

end MPOTensor
