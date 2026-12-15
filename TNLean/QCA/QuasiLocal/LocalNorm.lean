/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.QCA.QuasiLocal.LocalLimit

/-!
# The operator norm on the algebraic local algebra

Specializes the operator norm and C⋆-ring lemmas from `SpinSystem` (`SiteQuasiLocal.lean`) to the
one-dimensional homogeneous spin chain `SpinChain`. The global normed and C⋆-ring instances live on
`SpinSystem.AlgebraicLocalAlgebra`.

## References

* Cirac--Perez-Garcia--Schuch--Verstraete, arXiv:1703.09188, Appendix, lines 2285--2300.
-/

open scoped ComplexOrder

namespace SpinChain

attribute [local instance] CStarMatrix.instNorm CStarMatrix.instNormedAddCommGroup
  CStarMatrix.instNormedRing CStarMatrix.instCStarRing

/-- The operator norm of a local observable, defined from any finite-region representative.
Source: arXiv:1703.09188, Appendix, lines 2292--2296. -/
noncomputable abbrev algebraicLocalOperatorNorm (α : Type*) [Fintype α] [DecidableEq α]
    [Nonempty α] : AlgebraicLocalAlgebra α → ℝ :=
  SpinSystem.algebraicLocalOperatorNorm (fun _ : ℤ ↦ α)

@[simp]
lemma algebraicLocalOperatorNorm_localObservable (α : Type*) [Fintype α] [DecidableEq α]
    [Nonempty α] (Λ : Finset ℤ) (A : LocalAlgebra α Λ) :
    algebraicLocalOperatorNorm α (localObservable α Λ A) = ‖A‖ :=
  rfl

@[simp]
lemma norm_localObservable (α : Type*) [Fintype α] [DecidableEq α] [Nonempty α] (Λ : Finset ℤ)
    (A : LocalAlgebra α Λ) :
    ‖localObservable α Λ A‖ = ‖A‖ :=
  rfl

lemma norm_star_mul_self (α : Type*) [Fintype α] [DecidableEq α] [Nonempty α]
    (A : AlgebraicLocalAlgebra α) :
    ‖star A * A‖ = ‖A‖ * ‖A‖ :=
  SpinSystem.norm_star_mul_self (fun _ : ℤ ↦ α) A

lemma localObservable_isometry (α : Type*) [Fintype α] [DecidableEq α] [Nonempty α]
    (Λ : Finset ℤ) :
    Isometry (localObservable α Λ) :=
  SpinSystem.localObservable_isometry (fun _ : ℤ ↦ α) Λ

end SpinChain
