/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Algebra.Star.StarAlgHom
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Instances stated once

The facts below follow from general instances of Mathlib, but the search for them is long on the
spaces of this development (matrix algebras, Euclidean spaces, the quasi-local algebra) and is
repeated at every use of `map_sub`, `map_zero`, `map_mul`, `map_one` or
`LinearMap.toContinuousLinearMap`. With high priority they are found at once. All of them are
propositions, so no statement depends on which instance is used.
-/

@[expose] public section

/-- Scalar multiplication is continuous on complex Euclidean spaces. -/
instance (priority := high) EuclideanSpace.continuousSMul_complex {ι : Type*} [Finite ι] :
    ContinuousSMul ℂ (EuclideanSpace ℂ ι) :=
  have := Fintype.ofFinite ι
  inferInstance

section LinearMaps

variable {R M N : Type*} [Semiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N]
  [Module R N]

instance (priority := high) LinearMap.addMonoidHomClass_shortcut :
    AddMonoidHomClass (M →ₗ[R] N) M N :=
  SemilinearMapClass.instAddMonoidHomClass (σ := RingHom.id R) _

instance (priority := high) LinearMap.zeroHomClass_shortcut : ZeroHomClass (M →ₗ[R] N) M N :=
  AddMonoidHomClass.toZeroHomClass

instance (priority := high) LinearEquiv.addMonoidHomClass_shortcut :
    AddMonoidHomClass (M ≃ₗ[R] N) M N :=
  SemilinearMapClass.instAddMonoidHomClass (σ := RingHom.id R) _

instance (priority := high) LinearEquiv.zeroHomClass_shortcut : ZeroHomClass (M ≃ₗ[R] N) M N :=
  AddMonoidHomClass.toZeroHomClass

variable [TopologicalSpace M] [TopologicalSpace N]

instance (priority := high) ContinuousLinearMap.addMonoidHomClass_shortcut :
    AddMonoidHomClass (M →L[R] N) M N :=
  SemilinearMapClass.instAddMonoidHomClass (σ := RingHom.id R) _

instance (priority := high) ContinuousLinearMap.zeroHomClass_shortcut :
    ZeroHomClass (M →L[R] N) M N :=
  AddMonoidHomClass.toZeroHomClass

end LinearMaps

section StarAlgebraMaps

variable {R A B : Type*} [CommSemiring R] [Semiring A] [Semiring B] [Algebra R A] [Algebra R B]
  [Star A] [Star B]

private theorem StarAlgEquiv.ringHomClass_aux : RingHomClass (A ≃⋆ₐ[R] B) A B := inferInstance

instance (priority := high) StarAlgEquiv.monoidHomClass_shortcut :
    MonoidHomClass (A ≃⋆ₐ[R] B) A B :=
  StarAlgEquiv.ringHomClass_aux.toMonoidHomClass

instance (priority := high) StarAlgEquiv.oneHomClass_shortcut : OneHomClass (A ≃⋆ₐ[R] B) A B :=
  MonoidHomClass.toOneHomClass

instance (priority := high) StarAlgEquiv.mulHomClass_shortcut : MulHomClass (A ≃⋆ₐ[R] B) A B :=
  MonoidHomClass.toMulHomClass

instance (priority := high) StarAlgEquiv.addMonoidHomClass_shortcut :
    AddMonoidHomClass (A ≃⋆ₐ[R] B) A B :=
  StarAlgEquiv.ringHomClass_aux.toAddMonoidHomClass

instance (priority := high) StarAlgEquiv.zeroHomClass_shortcut : ZeroHomClass (A ≃⋆ₐ[R] B) A B :=
  AddMonoidHomClass.toZeroHomClass

private theorem StarAlgEquiv.mulActionHomClass_aux : MulActionHomClass (A ≃⋆ₐ[R] B) R A B :=
  inferInstance

instance (priority := high) StarAlgEquiv.mulActionHomClass_shortcut :
    MulActionHomClass (A ≃⋆ₐ[R] B) R A B :=
  StarAlgEquiv.mulActionHomClass_aux

private theorem StarAlgEquiv.starHomClass_aux : StarHomClass (A ≃⋆ₐ[R] B) A B :=
  inferInstance

instance (priority := high) StarAlgEquiv.starHomClass_shortcut : StarHomClass (A ≃⋆ₐ[R] B) A B :=
  StarAlgEquiv.starHomClass_aux

private theorem StarAlgHom.ringHomClass_aux : RingHomClass (A →⋆ₐ[R] B) A B := inferInstance

instance (priority := high) StarAlgHom.monoidHomClass_shortcut :
    MonoidHomClass (A →⋆ₐ[R] B) A B :=
  StarAlgHom.ringHomClass_aux.toMonoidHomClass

instance (priority := high) StarAlgHom.oneHomClass_shortcut : OneHomClass (A →⋆ₐ[R] B) A B :=
  MonoidHomClass.toOneHomClass

instance (priority := high) StarAlgHom.mulHomClass_shortcut : MulHomClass (A →⋆ₐ[R] B) A B :=
  MonoidHomClass.toMulHomClass

instance (priority := high) StarAlgHom.addMonoidHomClass_shortcut :
    AddMonoidHomClass (A →⋆ₐ[R] B) A B :=
  StarAlgHom.ringHomClass_aux.toAddMonoidHomClass

instance (priority := high) StarAlgHom.zeroHomClass_shortcut : ZeroHomClass (A →⋆ₐ[R] B) A B :=
  AddMonoidHomClass.toZeroHomClass

private theorem StarAlgHom.mulActionHomClass_aux : MulActionHomClass (A →⋆ₐ[R] B) R A B :=
  inferInstance

instance (priority := high) StarAlgHom.mulActionHomClass_shortcut :
    MulActionHomClass (A →⋆ₐ[R] B) R A B :=
  StarAlgHom.mulActionHomClass_aux

private theorem StarAlgHom.starHomClass_aux : StarHomClass (A →⋆ₐ[R] B) A B :=
  inferInstance

instance (priority := high) StarAlgHom.starHomClass_shortcut : StarHomClass (A →⋆ₐ[R] B) A B :=
  StarAlgHom.starHomClass_aux

end StarAlgebraMaps
