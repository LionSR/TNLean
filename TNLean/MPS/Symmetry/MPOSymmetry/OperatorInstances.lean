/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Analysis.Complex.Basic

/-!
# Direct instances for operators on finite-dimensional coordinate spaces

The modules on matrix-product-operator symmetries apply linear equivalences such as
`Matrix.toEuclideanLin`, and continuous linear maps on `EuclideanSpace ℂ ι`, to sums, differences
and scalar multiples. The general instance search for additivity of a linear equivalence, or for
continuity of scalar multiplication, then unfolds the large index types `ι` and takes a second or
more each time. The instances below give the short derivations first. They are propositions, so
they create no second structure, and they are active only in the namespace `MPSTensor.MPOSymmetry`.
-/

@[expose] public section

namespace MPSTensor.MPOSymmetry

/-- Scalar multiplication on a complex normed space is continuous. -/
scoped instance (priority := high) instContinuousSMulOfNormedSpace {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℂ E] : ContinuousSMul ℂ E :=
  IsBoundedSMul.continuousSMul

section LinearEquiv

variable {M N : Type*} [AddCommMonoid M] [AddCommMonoid N] [Module ℂ M] [Module ℂ N]

/-- A complex linear equivalence is an additive monoid homomorphism. -/
scoped instance (priority := high) instAddMonoidHomClassLinearEquiv :
    AddMonoidHomClass (M ≃ₗ[ℂ] N) M N :=
  DistribMulActionSemiHomClass.toAddMonoidHomClass

/-- A complex linear equivalence is additive. -/
scoped instance (priority := high) instAddHomClassLinearEquiv : AddHomClass (M ≃ₗ[ℂ] N) M N :=
  AddMonoidHomClass.toAddHomClass

/-- A complex linear equivalence maps zero to zero. -/
scoped instance (priority := high) instZeroHomClassLinearEquiv : ZeroHomClass (M ≃ₗ[ℂ] N) M N :=
  AddMonoidHomClass.toZeroHomClass

end LinearEquiv

end MPSTensor.MPOSymmetry
