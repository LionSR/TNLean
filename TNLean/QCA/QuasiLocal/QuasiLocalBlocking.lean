/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.QCA.QuasiLocal.AlgebraicBlocking
public import TNLean.QCA.QuasiLocal.QuasiLocal

/-!
# Blocking quasi-local observables

The algebraic-local site-blocking equivalence and its inverse are operator-norm isometries, so they
extend to an equivalence of quasi-local completions.  On finite observables, forward blocking
expands a blocked region, while reverse blocking uses the block hull of an arbitrary original
region.  Consequently finite support transports in both directions, and support on an exactly
expanded region is equivalent before and after blocking.

This file only constructs the quasi-local completion and transports finite support.  It does not
introduce scaled translations, blocked neighborhoods, propagation estimates, automorphism
conjugation, or transport of the QCA predicate.

## Main definitions

* `SpinChain.quasiLocalBlocking` — site blocking on quasi-local observable algebras.

## References

* Cirac--Perez-Garcia--Schuch--Verstraete, arXiv:1703.09188, Appendix, lines 2308 and
  2313--2320.
-/

@[expose] public section

open scoped ComplexOrder

namespace SpinChain

open SpinSystem

attribute [local instance] CStarMatrix.instNorm CStarMatrix.instNormedAddCommGroup
  CStarMatrix.instNormedRing CStarMatrix.instCStarRing

/-- Blocking consecutive groups of `L` sites extends to an equivalence between the blocked and
original quasi-local observable algebras.

This is the quasi-local completion of the site grouping used in
Cirac--Perez-Garcia--Schuch--Verstraete, arXiv:1703.09188, Appendix, lines 2308 and 2313--2320. -/
noncomputable def quasiLocalBlocking (α : Type*) [Fintype α] [DecidableEq α] [Nonempty α]
    (L : ℕ) [NeZero L] :
    QuasiLocalAlgebra (Fin L → α) ≃⋆ₐ[ℂ] QuasiLocalAlgebra α :=
  UniformSpace.Completion.mapStarAlgEquiv
    (algebraicLocalBlocking α L)
    (algebraicLocalBlocking_isometry α L).continuous
    (algebraicLocalBlocking_symm_isometry α L).continuous

/-- Quasi-local blocking acts by the completion map of algebraic-local blocking. -/
lemma quasiLocalBlocking_apply (α : Type*) [Fintype α] [DecidableEq α] [Nonempty α]
    (L : ℕ) [NeZero L] (A : QuasiLocalAlgebra (Fin L → α)) :
    quasiLocalBlocking α L A =
      UniformSpace.Completion.map (algebraicLocalBlocking α L) A :=
  rfl

/-- Quasi-local blocking agrees with algebraic-local blocking on the dense algebraic subalgebra. -/
@[simp]
lemma quasiLocalBlocking_algebraicToQuasiLocal (α : Type*) [Fintype α] [DecidableEq α]
    [Nonempty α] (L : ℕ) [NeZero L] (A : AlgebraicLocalAlgebra (Fin L → α)) :
    quasiLocalBlocking α L (algebraicToQuasiLocal _ A) =
      algebraicToQuasiLocal α (algebraicLocalBlocking α L A) :=
  UniformSpace.Completion.mapStarAlgEquiv_coe _ _ _ A

/-- Inverse quasi-local blocking agrees with inverse algebraic-local blocking on the dense
algebraic subalgebra. -/
@[simp]
lemma quasiLocalBlocking_symm_algebraicToQuasiLocal (α : Type*) [Fintype α] [DecidableEq α]
    [Nonempty α] (L : ℕ) [NeZero L] (A : AlgebraicLocalAlgebra α) :
    (quasiLocalBlocking α L).symm (algebraicToQuasiLocal α A) =
      algebraicToQuasiLocal _ ((algebraicLocalBlocking α L).symm A) :=
  UniformSpace.Completion.mapStarAlgEquiv_coe
    (algebraicLocalBlocking α L).symm
    (algebraicLocalBlocking_symm_isometry α L).continuous
    (algebraicLocalBlocking_isometry α L).continuous A

/-- Quasi-local blocking sends a finite blocked representative to its finite blocking on the
expanded original region. -/
lemma quasiLocalBlocking_quasiLocalObservable (α : Type*) [Fintype α] [DecidableEq α]
    [Nonempty α] (L : ℕ) [NeZero L] (Λ : Finset ℤ) (A : LocalAlgebra (Fin L → α) Λ) :
    quasiLocalBlocking α L (quasiLocalObservable _ Λ A) =
      quasiLocalObservable α (expandedRegion L Λ) (localBlocking α L Λ A) := by
  simp only [SpinSystem.quasiLocalObservable, StarAlgHom.comp_apply,
    quasiLocalBlocking_algebraicToQuasiLocal, algebraicLocalBlocking_localObservable]

/-- Inverse quasi-local blocking enlarges an arbitrary finite original region to its block hull and
then applies inverse finite blocking. -/
lemma quasiLocalBlocking_symm_quasiLocalObservable (α : Type*) [Fintype α] [DecidableEq α]
    [Nonempty α] (L : ℕ) [NeZero L] (Δ : Finset ℤ) (A : LocalAlgebra α Δ) :
    (quasiLocalBlocking α L).symm (quasiLocalObservable α Δ A) =
      quasiLocalObservable _ (blockHull L Δ)
        ((localBlocking α L (blockHull L Δ)).symm
          (localInclusion (subset_expandedRegion_blockHull L Δ) A)) := by
  simp only [SpinSystem.quasiLocalObservable, StarAlgHom.comp_apply,
    quasiLocalBlocking_symm_algebraicToQuasiLocal,
    algebraicLocalBlocking_symm_localObservable]

/-- On an expanded region, inverse quasi-local blocking is exactly inverse finite blocking. -/
lemma quasiLocalBlocking_symm_quasiLocalObservable_expandedRegion
    (α : Type*) [Fintype α] [DecidableEq α] [Nonempty α] (L : ℕ) [NeZero L] (Λ : Finset ℤ)
    (A : LocalAlgebra α (expandedRegion L Λ)) :
    (quasiLocalBlocking α L).symm
        (quasiLocalObservable α (expandedRegion L Λ) A) =
      quasiLocalObservable _ Λ ((localBlocking α L Λ).symm A) := by
  simp only [SpinSystem.quasiLocalObservable, StarAlgHom.comp_apply,
    quasiLocalBlocking_symm_algebraicToQuasiLocal,
    algebraicLocalBlocking_symm_localObservable_expandedRegion]

/-- Quasi-local blocking preserves the operator norm. -/
@[simp]
lemma norm_quasiLocalBlocking (α : Type*) [Fintype α] [DecidableEq α] [Nonempty α]
    (L : ℕ) [NeZero L] (A : QuasiLocalAlgebra (Fin L → α)) :
    ‖quasiLocalBlocking α L A‖ = ‖A‖ :=
  StarAlgEquiv.norm_map (quasiLocalBlocking α L) A

/-- Quasi-local blocking is an operator-norm isometry. -/
lemma quasiLocalBlocking_isometry (α : Type*) [Fintype α] [DecidableEq α] [Nonempty α]
    (L : ℕ) [NeZero L] :
    Isometry (quasiLocalBlocking α L) :=
  StarAlgEquiv.isometry (quasiLocalBlocking α L)

/-- Forward quasi-local blocking sends support in a blocked region to support in its expanded
original region. -/
lemma quasiLocalBlocking_supportedIn
    (α : Type*) [Fintype α] [DecidableEq α] [Nonempty α] (L : ℕ) [NeZero L]
    {A : QuasiLocalAlgebra (Fin L → α)} {Λ : Finset ℤ}
    (hA : QuasiLocalSupportedIn A Λ) :
    QuasiLocalSupportedIn (quasiLocalBlocking α L A) (expandedRegion L Λ) := by
  obtain ⟨a, rfl⟩ := hA
  exact ⟨localBlocking α L Λ a, (quasiLocalBlocking_quasiLocalObservable α L Λ a).symm⟩

/-- Reverse quasi-local blocking sends support in an original region to support in its block
hull. -/
lemma quasiLocalBlocking_symm_supportedIn
    (α : Type*) [Fintype α] [DecidableEq α] [Nonempty α] (L : ℕ) [NeZero L]
    {A : QuasiLocalAlgebra α} {Δ : Finset ℤ} (hA : QuasiLocalSupportedIn A Δ) :
    QuasiLocalSupportedIn ((quasiLocalBlocking α L).symm A) (blockHull L Δ) := by
  obtain ⟨a, rfl⟩ := hA
  exact ⟨_, (quasiLocalBlocking_symm_quasiLocalObservable α L Δ a).symm⟩

/-- A blocked observable is supported in `Λ` exactly when its quasi-local blocking is supported in
the expanded original region. -/
lemma quasiLocalBlocking_supportedIn_expandedRegion_iff
    (α : Type*) [Fintype α] [DecidableEq α] [Nonempty α] (L : ℕ) [NeZero L]
    {A : QuasiLocalAlgebra (Fin L → α)} {Λ : Finset ℤ} :
    QuasiLocalSupportedIn (quasiLocalBlocking α L A) (expandedRegion L Λ) ↔
      QuasiLocalSupportedIn A Λ := by
  constructor
  · intro hA
    have h := quasiLocalBlocking_symm_supportedIn α L hA
    simpa only [StarAlgEquiv.symm_apply_apply, blockHull_expandedRegion] using h
  · exact quasiLocalBlocking_supportedIn α L

/-- Forward quasi-local blocking maps the finite-region observable algebra on `Λ` onto the
finite-region observable algebra on the expanded region `expandedRegion L Λ`. -/
lemma quasiLocalBlocking_range
    (α : Type*) [Fintype α] [DecidableEq α] [Nonempty α] (L : ℕ) [NeZero L] (Λ : Finset ℤ) :
    ((quasiLocalObservable (Fin L → α) Λ).range).map (quasiLocalBlocking α L).toStarAlgHom =
      (quasiLocalObservable α (expandedRegion L Λ)).range := by
  ext x
  simp only [StarSubalgebra.mem_map, StarAlgEquiv.toStarAlgHom_apply]
  constructor
  · rintro ⟨_, ⟨A, rfl⟩, rfl⟩
    exact ⟨localBlocking α L Λ A, (quasiLocalBlocking_quasiLocalObservable α L Λ A).symm⟩
  · rintro ⟨B, rfl⟩
    exact ⟨quasiLocalObservable _ Λ ((localBlocking α L Λ).symm B), ⟨_, rfl⟩, by
      rw [quasiLocalBlocking_quasiLocalObservable, StarAlgEquiv.apply_symm_apply]; rfl⟩

end SpinChain
