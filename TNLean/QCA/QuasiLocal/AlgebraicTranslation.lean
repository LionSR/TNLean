/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.QCA.LocalAlgebra.Translation
import TNLean.QCA.QuasiLocal.LocalNorm

/-!
# Translations of algebraic-local observables

Finite-region translations on an additive abelian lattice `V` (`[AddCommGroup V]`) induce an
additive action by norm-preserving star-algebra equivalences on
`SpinSystem.AlgebraicLocalAlgebra (fun _ : V ↦ α)`, specialized to `V = ℤ` in `namespace SpinChain`.

## Main definitions

* `SpinSystem.algebraicLocalTranslationHom`, `SpinSystem.algebraicLocalTranslation` — lattice
  translations on `SpinSystem.AlgebraicLocalAlgebra (fun _ : V ↦ α)`.
* `SpinChain.algebraicLocalTranslationHom`, `SpinChain.algebraicLocalTranslation` — the `V = ℤ`
  specializations.

## References

* Cirac--Perez-Garcia--Schuch--Verstraete, arXiv:1703.09188, Appendix, lines 2292--2306.
* Schumacher--Werner, quant-ph/0405174, Definition 1, lines 287--293.
-/

open scoped ComplexOrder

namespace SpinSystem

attribute [local instance] CStarMatrix.instNorm CStarMatrix.instNormedAddCommGroup
  CStarMatrix.instNormedRing CStarMatrix.instCStarRing

section AlgebraicTranslation

variable (V α : Type*) [AddCommGroup V] [DecidableEq V] [Fintype α] [DecidableEq α]

/-- Translation of finite-region representatives induces a star-algebra homomorphism on
`AlgebraicLocalAlgebra (fun _ : V ↦ α)`. -/
noncomputable def algebraicLocalTranslationHom (a : V) :
    AlgebraicLocalAlgebra (fun _ : V ↦ α) →⋆ₐ[ℂ] AlgebraicLocalAlgebra (fun _ : V ↦ α) :=
  algebraicLocalAlgebraLift
    (fun Λ ↦ (localObservable (fun _ : V ↦ α) (translateRegion a Λ)).comp
      (localTranslation α a Λ).toStarAlgHom)
    (fun _ _ h A ↦ by
      change localObservable (fun _ : V ↦ α) _
          (localTranslation α a _ (localInclusion (X := fun _ : V ↦ α) h A)) = _
      rw [localTranslation_localInclusion, localObservable_localInclusion]
      rfl)

@[simp]
lemma algebraicLocalTranslationHom_localObservable (a : V) (Λ : Finset V)
    (A : LocalAlgebra (fun _ : V ↦ α) Λ) :
    algebraicLocalTranslationHom V α a (localObservable (fun _ : V ↦ α) Λ A) =
      localObservable (fun _ : V ↦ α) (translateRegion a Λ) (localTranslation α a Λ A) :=
  rfl

@[simp]
lemma algebraicLocalTranslationHom_zero :
    algebraicLocalTranslationHom V α 0 =
      StarAlgHom.id ℂ (AlgebraicLocalAlgebra (fun _ : V ↦ α)) := by
  apply algebraicLocalAlgebra_starAlgHom_ext
  intro Λ
  ext A
  exact localObservable_reindex_eq (X := fun _ : V ↦ α) (translateRegion_zero Λ)
    (configTranslation α 0 Λ) (Equiv.refl _)
    (fun x i ↦ by change x _ = x i; congr 1; apply Subtype.ext; simp) A

lemma algebraicLocalTranslationHom_add (a b : V) :
    (algebraicLocalTranslationHom V α b).comp (algebraicLocalTranslationHom V α a) =
      algebraicLocalTranslationHom V α (a + b) := by
  apply algebraicLocalAlgebra_starAlgHom_ext
  intro Λ
  ext A
  exact localObservable_reindex_eq (X := fun _ : V ↦ α) (translateRegion_add a b Λ)
    ((configTranslation α a Λ).trans (configTranslation α b (translateRegion a Λ)))
    (configTranslation α (a + b) Λ)
    (fun x i ↦ by change x _ = x _; congr 1; apply Subtype.ext; simp [add_assoc]) A

private lemma algebraicLocalTranslationHom_cancel (a : V)
    (C : AlgebraicLocalAlgebra (fun _ : V ↦ α)) :
    algebraicLocalTranslationHom V α (-a) (algebraicLocalTranslationHom V α a C) = C := by
  rw [← StarAlgHom.comp_apply, algebraicLocalTranslationHom_add, add_neg_cancel,
    algebraicLocalTranslationHom_zero]
  rfl

/-- Lattice translation `τ_a` as a star-algebra equivalence of `AlgebraicLocalAlgebra (fun _ ↦ α)`.
Sources: arXiv:1703.09188, Appendix, lines 2292--2298; SW lines 287--293. -/
noncomputable def algebraicLocalTranslation (a : V) :
    AlgebraicLocalAlgebra (fun _ : V ↦ α) ≃⋆ₐ[ℂ] AlgebraicLocalAlgebra (fun _ : V ↦ α) where
  __ := algebraicLocalTranslationHom V α a
  invFun := algebraicLocalTranslationHom V α (-a)
  left_inv := algebraicLocalTranslationHom_cancel V α a
  right_inv A := by
    change algebraicLocalTranslationHom V α a (algebraicLocalTranslationHom V α (-a) A) = A
    simpa only [neg_neg] using algebraicLocalTranslationHom_cancel V α (-a) A
  map_smul' := map_smul (algebraicLocalTranslationHom V α a)

@[simp]
lemma algebraicLocalTranslation_apply (a : V) (A : AlgebraicLocalAlgebra (fun _ : V ↦ α)) :
    algebraicLocalTranslation V α a A = algebraicLocalTranslationHom V α a A :=
  rfl

lemma algebraicLocalTranslation_localObservable (a : V) (Λ : Finset V)
    (A : LocalAlgebra (fun _ : V ↦ α) Λ) :
    algebraicLocalTranslation V α a (localObservable (fun _ : V ↦ α) Λ A) =
      localObservable (fun _ : V ↦ α) (translateRegion a Λ) (localTranslation α a Λ A) :=
  rfl

@[simp]
lemma algebraicLocalTranslation_zero :
    algebraicLocalTranslation V α 0 =
      StarAlgEquiv.refl ℂ (AlgebraicLocalAlgebra (fun _ : V ↦ α)) := by
  ext A
  simp

lemma algebraicLocalTranslation_add (a b : V) :
    (algebraicLocalTranslation V α a).trans (algebraicLocalTranslation V α b) =
      algebraicLocalTranslation V α (a + b) := by
  ext A
  exact DFunLike.congr_fun (algebraicLocalTranslationHom_add V α a b) A

@[simp]
lemma algebraicLocalTranslation_symm (a : V) :
    (algebraicLocalTranslation V α a).symm = algebraicLocalTranslation V α (-a) := by
  ext A
  rfl

lemma algebraicLocalTranslation_supportedIn (a : V)
    {A : AlgebraicLocalAlgebra (fun _ : V ↦ α)} {Λ : Finset V} (hA : SupportedIn A Λ) :
    SupportedIn (algebraicLocalTranslation V α a A) (translateRegion a Λ) := by
  obtain ⟨B, rfl⟩ := hA
  exact ⟨localTranslation α a Λ B, (algebraicLocalTranslation_localObservable V α a Λ B).symm⟩

lemma algebraicLocalTranslation_supportedIn_iff (a : V)
    (A : AlgebraicLocalAlgebra (fun _ : V ↦ α)) (Λ : Finset V) :
    SupportedIn A Λ ↔ SupportedIn (algebraicLocalTranslation V α a A) (translateRegion a Λ) := by
  constructor
  · exact algebraicLocalTranslation_supportedIn V α a
  · intro hA
    have h := algebraicLocalTranslation_supportedIn V α (-a) hA
    rw [← StarAlgEquiv.trans_apply, algebraicLocalTranslation_add, add_neg_cancel,
      algebraicLocalTranslation_zero, StarAlgEquiv.coe_refl, id_eq,
      translateRegion_add a (-a), add_neg_cancel, translateRegion_zero] at h
    exact h

lemma norm_algebraicLocalTranslation [Nonempty α] (a : V)
    (A : AlgebraicLocalAlgebra (fun _ : V ↦ α)) :
    ‖algebraicLocalTranslation V α a A‖ = ‖A‖ :=
  A.induction _ fun Λ A ↦ localTranslation_norm α a Λ A

lemma algebraicLocalTranslation_isometry [Nonempty α] (a : V) :
    Isometry (algebraicLocalTranslation V α a) :=
  AddMonoidHomClass.isometry_of_norm (algebraicLocalTranslation V α a)
    (norm_algebraicLocalTranslation V α a)

end AlgebraicTranslation

end SpinSystem

namespace SpinChain

attribute [local instance] CStarMatrix.instNorm CStarMatrix.instNormedAddCommGroup
  CStarMatrix.instNormedRing CStarMatrix.instCStarRing

noncomputable abbrev algebraicLocalTranslationHom (α : Type*) [Fintype α] [DecidableEq α]
    (a : ℤ) : AlgebraicLocalAlgebra α →⋆ₐ[ℂ] AlgebraicLocalAlgebra α :=
  SpinSystem.algebraicLocalTranslationHom ℤ α a

@[simp]
lemma algebraicLocalTranslationHom_localObservable (α : Type*) [Fintype α] [DecidableEq α]
    (a : ℤ) (Λ : Finset ℤ) (A : LocalAlgebra α Λ) :
    algebraicLocalTranslationHom α a (localObservable α Λ A) =
      localObservable α (translateRegion a Λ) (localTranslation α a Λ A) :=
  rfl

@[simp]
lemma algebraicLocalTranslationHom_zero (α : Type*) [Fintype α] [DecidableEq α] :
    algebraicLocalTranslationHom α 0 = StarAlgHom.id ℂ (AlgebraicLocalAlgebra α) :=
  SpinSystem.algebraicLocalTranslationHom_zero ℤ α

lemma algebraicLocalTranslationHom_add (α : Type*) [Fintype α] [DecidableEq α] (a b : ℤ) :
    (algebraicLocalTranslationHom α b).comp (algebraicLocalTranslationHom α a) =
      algebraicLocalTranslationHom α (a + b) :=
  SpinSystem.algebraicLocalTranslationHom_add ℤ α a b

noncomputable abbrev algebraicLocalTranslation (α : Type*) [Fintype α] [DecidableEq α] (a : ℤ) :
    AlgebraicLocalAlgebra α ≃⋆ₐ[ℂ] AlgebraicLocalAlgebra α :=
  SpinSystem.algebraicLocalTranslation ℤ α a

@[simp]
lemma algebraicLocalTranslation_apply (α : Type*) [Fintype α] [DecidableEq α] (a : ℤ)
    (A : AlgebraicLocalAlgebra α) :
    algebraicLocalTranslation α a A = algebraicLocalTranslationHom α a A :=
  rfl

lemma algebraicLocalTranslation_localObservable (α : Type*) [Fintype α] [DecidableEq α] (a : ℤ)
    (Λ : Finset ℤ) (A : LocalAlgebra α Λ) :
    algebraicLocalTranslation α a (localObservable α Λ A) =
      localObservable α (translateRegion a Λ) (localTranslation α a Λ A) :=
  rfl

@[simp]
lemma algebraicLocalTranslation_zero (α : Type*) [Fintype α] [DecidableEq α] :
    algebraicLocalTranslation α 0 = StarAlgEquiv.refl ℂ (AlgebraicLocalAlgebra α) :=
  SpinSystem.algebraicLocalTranslation_zero ℤ α

lemma algebraicLocalTranslation_add (α : Type*) [Fintype α] [DecidableEq α] (a b : ℤ) :
    (algebraicLocalTranslation α a).trans (algebraicLocalTranslation α b) =
      algebraicLocalTranslation α (a + b) :=
  SpinSystem.algebraicLocalTranslation_add ℤ α a b

@[simp]
lemma algebraicLocalTranslation_symm (α : Type*) [Fintype α] [DecidableEq α] (a : ℤ) :
    (algebraicLocalTranslation α a).symm = algebraicLocalTranslation α (-a) :=
  SpinSystem.algebraicLocalTranslation_symm ℤ α a

lemma algebraicLocalTranslation_supportedIn (α : Type*) [Fintype α] [DecidableEq α] (a : ℤ)
    {A : AlgebraicLocalAlgebra α} {Λ : Finset ℤ} (hA : SupportedIn A Λ) :
    SupportedIn (algebraicLocalTranslation α a A) (translateRegion a Λ) :=
  SpinSystem.algebraicLocalTranslation_supportedIn ℤ α a hA

lemma algebraicLocalTranslation_supportedIn_iff (α : Type*) [Fintype α] [DecidableEq α] (a : ℤ)
    (A : AlgebraicLocalAlgebra α) (Λ : Finset ℤ) :
    SupportedIn A Λ ↔
      SupportedIn (algebraicLocalTranslation α a A) (translateRegion a Λ) :=
  SpinSystem.algebraicLocalTranslation_supportedIn_iff ℤ α a A Λ

lemma norm_algebraicLocalTranslation (α : Type*) [Fintype α] [DecidableEq α] [Nonempty α]
    (a : ℤ) (A : AlgebraicLocalAlgebra α) :
    ‖algebraicLocalTranslation α a A‖ = ‖A‖ :=
  SpinSystem.norm_algebraicLocalTranslation ℤ α a A

lemma algebraicLocalTranslation_isometry (α : Type*) [Fintype α] [DecidableEq α] [Nonempty α]
    (a : ℤ) :
    Isometry (algebraicLocalTranslation α a) :=
  SpinSystem.algebraicLocalTranslation_isometry ℤ α a

end SpinChain
