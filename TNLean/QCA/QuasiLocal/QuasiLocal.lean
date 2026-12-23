/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.QCA.QuasiLocal.LocalNorm

/-!
# The quasi-local algebra of a one-dimensional spin chain

Specializes `SpinSystem.QuasiLocalAlgebra`, `SpinSystem.algebraicToQuasiLocal`,
`SpinSystem.quasiLocalObservable`, `SpinSystem.QuasiLocalSupportedIn`, and
`SpinSystem.matrixToQuasiLocalObservable` to the one-dimensional homogeneous spin chain.

## References

* Cirac--Perez-Garcia--Schuch--Verstraete, arXiv:1703.09188, Appendix, lines 2285--2300.
-/

open scoped ComplexOrder

namespace SpinChain

attribute [local instance] CStarMatrix.instNorm CStarMatrix.instNormedAddCommGroup
  CStarMatrix.instNormedRing CStarMatrix.instCStarRing

/-- The quasi-local observable algebra is the operator-norm completion of `AlgebraicLocalAlgebra α`.
Source: arXiv:1703.09188, Appendix, lines 2292--2300. -/
abbrev QuasiLocalAlgebra (α : Type*) [Fintype α] [DecidableEq α] [Nonempty α] :=
  SpinSystem.QuasiLocalAlgebra (fun _ : ℤ ↦ α)

section Instances

/-! The search for these instances through the C⋆-algebra structure of the completion is long
and is repeated at every linear map and product, so they are stated once. -/

variable (α : Type*) [Fintype α] [DecidableEq α] [Nonempty α]

noncomputable instance (priority := high) : AddCommMonoid (QuasiLocalAlgebra α) := inferInstance

noncomputable instance (priority := high) : Module ℂ (QuasiLocalAlgebra α) := inferInstance

noncomputable instance (priority := high) : TopologicalSpace (QuasiLocalAlgebra α) := inferInstance

noncomputable instance (priority := high) : Mul (QuasiLocalAlgebra α) := inferInstance

noncomputable instance (priority := high) : Star (QuasiLocalAlgebra α) := inferInstance

end Instances

/-- Canonical dense embedding `AlgebraicLocalAlgebra α →⋆ₐ[ℂ] QuasiLocalAlgebra α`.
Source: arXiv:1703.09188, Appendix, lines 2296--2300. -/
noncomputable abbrev algebraicToQuasiLocal (α : Type*) [Fintype α] [DecidableEq α] [Nonempty α] :
    AlgebraicLocalAlgebra α →⋆ₐ[ℂ] QuasiLocalAlgebra α :=
  SpinSystem.algebraicToQuasiLocal (fun _ : ℤ ↦ α)

/-- Canonical map from `LocalAlgebra α Λ` into `QuasiLocalAlgebra α`.
Source: arXiv:1703.09188, Appendix, lines 2285--2300. -/
noncomputable abbrev quasiLocalObservable (α : Type*) [Fintype α] [DecidableEq α] [Nonempty α]
    (Λ : Finset ℤ) : LocalAlgebra α Λ →⋆ₐ[ℂ] QuasiLocalAlgebra α :=
  SpinSystem.quasiLocalObservable (fun _ : ℤ ↦ α) Λ

@[simp]
theorem norm_algebraicToQuasiLocal (α : Type*) [Fintype α] [DecidableEq α] [Nonempty α]
    (A : AlgebraicLocalAlgebra α) :
    ‖algebraicToQuasiLocal α A‖ = ‖A‖ :=
  SpinSystem.norm_algebraicToQuasiLocal (fun _ : ℤ ↦ α) A

@[simp]
theorem norm_quasiLocalObservable (α : Type*) [Fintype α] [DecidableEq α] [Nonempty α]
    (Λ : Finset ℤ) (A : LocalAlgebra α Λ) :
    ‖quasiLocalObservable α Λ A‖ = ‖A‖ :=
  SpinSystem.norm_quasiLocalObservable (fun _ : ℤ ↦ α) Λ A

theorem quasiLocalObservable_isometry (α : Type*) [Fintype α] [DecidableEq α] [Nonempty α]
    (Λ : Finset ℤ) :
    Isometry (quasiLocalObservable α Λ) :=
  SpinSystem.quasiLocalObservable_isometry (fun _ : ℤ ↦ α) Λ

theorem quasiLocalObservable_injective (α : Type*) [Fintype α] [DecidableEq α] [Nonempty α]
    (Λ : Finset ℤ) :
    Function.Injective (quasiLocalObservable α Λ) :=
  SpinSystem.quasiLocalObservable_injective (fun _ : ℤ ↦ α) Λ

@[simp]
theorem quasiLocalObservable_localInclusion (α : Type*) [Fintype α] [DecidableEq α] [Nonempty α]
    {Λ Γ : Finset ℤ} (h : Λ ⊆ Γ) (A : LocalAlgebra α Λ) :
    quasiLocalObservable α Γ (localInclusion h A) = quasiLocalObservable α Λ A :=
  SpinSystem.quasiLocalObservable_localInclusion (fun _ : ℤ ↦ α) h A

theorem denseRange_algebraicToQuasiLocal (α : Type*) [Fintype α] [DecidableEq α] [Nonempty α] :
    DenseRange (algebraicToQuasiLocal α) :=
  SpinSystem.denseRange_algebraicToQuasiLocal (fun _ : ℤ ↦ α)

theorem dense_iUnion_range_quasiLocalObservable (α : Type*) [Fintype α] [DecidableEq α]
    [Nonempty α] :
    Dense (⋃ Λ : Finset ℤ, Set.range (quasiLocalObservable α Λ)) :=
  SpinSystem.dense_iUnion_range_quasiLocalObservable (fun _ : ℤ ↦ α)

/-- A quasi-local observable is supported in `Λ` when it belongs to the range of
`quasiLocalObservable α Λ`. Source: arXiv:1703.09188, Appendix, lines 2292--2298. -/
abbrev QuasiLocalSupportedIn {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (x : QuasiLocalAlgebra α) (Λ : Finset ℤ) : Prop :=
  x ∈ Set.range (quasiLocalObservable α Λ)

namespace QuasiLocalSupportedIn

variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
  {x : QuasiLocalAlgebra α} {Λ Γ : Finset ℤ}

lemma quasiLocalObservable (A : LocalAlgebra α Λ) :
    QuasiLocalSupportedIn (SpinChain.quasiLocalObservable α Λ A) Λ :=
  SpinSystem.QuasiLocalSupportedIn.quasiLocalObservable (X := fun _ : ℤ ↦ α) A

lemma iff_exists :
    QuasiLocalSupportedIn x Λ ↔
      ∃ A : LocalAlgebra α Λ, SpinChain.quasiLocalObservable α Λ A = x :=
  Iff.rfl

lemma mono (hx : QuasiLocalSupportedIn x Λ) (hΛΓ : Λ ⊆ Γ) : QuasiLocalSupportedIn x Γ :=
  SpinSystem.QuasiLocalSupportedIn.mono (X := fun _ : ℤ ↦ α) hx hΛΓ

end QuasiLocalSupportedIn

/-- Canonical star-algebra homomorphism from ordinary finite-region matrices into
`QuasiLocalAlgebra α`. Sources: arXiv:1703.09188, lines 2292--2298; GNVW, lines 1251--1274. -/
noncomputable abbrev matrixToQuasiLocalObservable (α : Type*) [Fintype α] [DecidableEq α]
    [Nonempty α] (Λ : Finset ℤ) :
    Matrix (Config α Λ) (Config α Λ) ℂ →⋆ₐ[ℂ] QuasiLocalAlgebra α :=
  SpinSystem.matrixToQuasiLocalObservable (fun _ : ℤ ↦ α) Λ

theorem matrixToQuasiLocalObservable_supportedIn (α : Type*) [Fintype α] [DecidableEq α]
    [Nonempty α] (Λ : Finset ℤ) (a : Matrix (Config α Λ) (Config α Λ) ℂ) :
    QuasiLocalSupportedIn (matrixToQuasiLocalObservable α Λ a) Λ :=
  SpinSystem.matrixToQuasiLocalObservable_supportedIn (fun _ : ℤ ↦ α) Λ a

end SpinChain
