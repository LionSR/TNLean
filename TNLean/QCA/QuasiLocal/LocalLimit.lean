/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.QCA.LocalAlgebra.LocalAlgebra
import TNLean.QCA.QuasiLocal.SiteQuasiLocal

/-!
# The algebraic local algebra of a one-dimensional spin chain

Specializes `SpinSystem.AlgebraicLocalAlgebra`, `SpinSystem.localObservable`,
`SpinSystem.algebraicLocalAlgebraLift`, and `SpinSystem.SupportedIn` to the one-dimensional
homogeneous spin chain (`V = ℤ`, `X = fun _ ↦ α`).

## References

* Cirac--Perez-Garcia--Schuch--Verstraete, arXiv:1703.09188, Appendix, lines 2285--2300.
* Schumacher--Werner, quant-ph/0405174, Definition 1.
-/

namespace SpinChain

/-- The transition map in the directed system of finite-region local algebras. -/
noncomputable abbrev localAlgebraMap (α : Type*) [Fintype α] [DecidableEq α]
    (Λ Γ : Finset ℤ) (h : Λ ⊆ Γ) :
    LocalAlgebra α Λ →⋆ₐ[ℂ] LocalAlgebra α Γ :=
  SpinSystem.localAlgebraMap (fun _ : ℤ ↦ α) Λ Γ h

/-- The algebraic local algebra of a spin chain.
Source: arXiv:1703.09188, Appendix, lines 2292--2296. -/
abbrev AlgebraicLocalAlgebra (α : Type*) [Fintype α] [DecidableEq α] :=
  SpinSystem.AlgebraicLocalAlgebra (fun _ : ℤ ↦ α)

/-- Canonical inclusion of the local algebra on `Λ` into `AlgebraicLocalAlgebra α`.
Source: arXiv:1703.09188, Appendix, lines 2292--2295. -/
noncomputable abbrev localObservable (α : Type*) [Fintype α] [DecidableEq α] (Λ : Finset ℤ) :
    LocalAlgebra α Λ →⋆ₐ[ℂ] AlgebraicLocalAlgebra α :=
  SpinSystem.localObservable (fun _ : ℤ ↦ α) Λ

@[simp]
lemma localObservable_localInclusion (α : Type*) [Fintype α] [DecidableEq α]
    {Λ Γ : Finset ℤ} (h : Λ ⊆ Γ) (A : LocalAlgebra α Λ) :
    localObservable α Γ (localInclusion h A) = localObservable α Λ A :=
  SpinSystem.localObservable_localInclusion (fun _ : ℤ ↦ α) h A

lemma localObservable_injective (α : Type*) [Fintype α] [DecidableEq α] [Nonempty α]
    (Λ : Finset ℤ) :
    Function.Injective (localObservable α Λ) :=
  SpinSystem.localObservable_injective (fun _ : ℤ ↦ α) Λ

section UniversalProperty

variable {α : Type*} [Fintype α] [DecidableEq α]
  {B : Type*} [Semiring B] [Star B] [Algebra ℂ B]

noncomputable abbrev algebraicLocalAlgebraLift
    (g : (Λ : Finset ℤ) → LocalAlgebra α Λ →⋆ₐ[ℂ] B)
    (hg : ∀ (Λ Γ : Finset ℤ) (h : Λ ⊆ Γ) (A : LocalAlgebra α Λ),
      g Γ (localInclusion h A) = g Λ A) :
    AlgebraicLocalAlgebra α →⋆ₐ[ℂ] B :=
  SpinSystem.algebraicLocalAlgebraLift (X := fun _ : ℤ ↦ α) g hg

@[simp]
lemma algebraicLocalAlgebraLift_localObservable
    (g : (Λ : Finset ℤ) → LocalAlgebra α Λ →⋆ₐ[ℂ] B)
    (hg : ∀ (Λ Γ : Finset ℤ) (h : Λ ⊆ Γ) (A : LocalAlgebra α Λ),
      g Γ (localInclusion h A) = g Λ A)
    (Λ : Finset ℤ) (A : LocalAlgebra α Λ) :
    algebraicLocalAlgebraLift g hg (localObservable α Λ A) = g Λ A :=
  rfl

@[ext]
lemma algebraicLocalAlgebra_starAlgHom_ext {f g : AlgebraicLocalAlgebra α →⋆ₐ[ℂ] B}
    (h : ∀ Λ, f.comp (localObservable α Λ) = g.comp (localObservable α Λ)) : f = g :=
  SpinSystem.algebraicLocalAlgebra_starAlgHom_ext (X := fun _ : ℤ ↦ α) h

lemma algebraicLocalAlgebraLift_unique
    (g : (Λ : Finset ℤ) → LocalAlgebra α Λ →⋆ₐ[ℂ] B)
    (hg : ∀ (Λ Γ : Finset ℤ) (h : Λ ⊆ Γ) (A : LocalAlgebra α Λ),
      g Γ (localInclusion h A) = g Λ A)
    (f : AlgebraicLocalAlgebra α →⋆ₐ[ℂ] B)
    (hf : ∀ Λ, f.comp (localObservable α Λ) = g Λ) :
    f = algebraicLocalAlgebraLift g hg := by
  apply algebraicLocalAlgebra_starAlgHom_ext
  intro Λ
  rw [hf]
  ext A
  exact (algebraicLocalAlgebraLift_localObservable g hg Λ A).symm

end UniversalProperty

/-- A local observable is supported in `Λ` when it has a representative in `LocalAlgebra α Λ`.
Source: arXiv:1703.09188, Appendix, lines 2292--2296. -/
abbrev SupportedIn {α : Type*} [Fintype α] [DecidableEq α]
    (A : AlgebraicLocalAlgebra α) (Λ : Finset ℤ) : Prop :=
  SpinSystem.SupportedIn (X := fun _ : ℤ ↦ α) A Λ

namespace SupportedIn

variable {α : Type*} [Fintype α] [DecidableEq α]
  {A B : AlgebraicLocalAlgebra α} {Λ Γ : Finset ℤ}

lemma mono (hA : SupportedIn A Λ) (hΛΓ : Λ ⊆ Γ) : SupportedIn A Γ :=
  SpinSystem.SupportedIn.mono (X := fun _ : ℤ ↦ α) hA hΛΓ

lemma union_left (hA : SupportedIn A Λ) : SupportedIn A (Λ ∪ Γ) :=
  SpinSystem.SupportedIn.union_left (X := fun _ : ℤ ↦ α) hA

lemma union_right (hA : SupportedIn A Γ) : SupportedIn A (Λ ∪ Γ) :=
  SpinSystem.SupportedIn.union_right (X := fun _ : ℤ ↦ α) hA

lemma add (hA : SupportedIn A Λ) (hB : SupportedIn B Γ) : SupportedIn (A + B) (Λ ∪ Γ) :=
  SpinSystem.SupportedIn.add (X := fun _ : ℤ ↦ α) hA hB

lemma mul (hA : SupportedIn A Λ) (hB : SupportedIn B Γ) : SupportedIn (A * B) (Λ ∪ Γ) :=
  SpinSystem.SupportedIn.mul (X := fun _ : ℤ ↦ α) hA hB

lemma star (hA : SupportedIn A Λ) : SupportedIn (star A) Λ :=
  SpinSystem.SupportedIn.star (X := fun _ : ℤ ↦ α) hA

lemma zero (α : Type*) [Fintype α] [DecidableEq α] (Λ : Finset ℤ) :
    SupportedIn (0 : AlgebraicLocalAlgebra α) Λ :=
  SpinSystem.SupportedIn.zero (fun _ : ℤ ↦ α) Λ

lemma one (α : Type*) [Fintype α] [DecidableEq α] (Λ : Finset ℤ) :
    SupportedIn (1 : AlgebraicLocalAlgebra α) Λ :=
  SpinSystem.SupportedIn.one (fun _ : ℤ ↦ α) Λ

end SupportedIn

lemma exists_supportedIn {α : Type*} [Fintype α] [DecidableEq α]
    (A : AlgebraicLocalAlgebra α) : ∃ Λ : Finset ℤ, SupportedIn A Λ :=
  SpinSystem.exists_supportedIn (X := fun _ : ℤ ↦ α) A

end SpinChain
