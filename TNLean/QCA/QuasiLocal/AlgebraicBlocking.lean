/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.QCA.LocalAlgebra.Blocking
public import TNLean.QCA.QuasiLocal.QuasiLocal

/-!
# Blocking algebraic-local observables

Finite-region site blocking commutes with the canonical identity-tensor inclusions.  It therefore
extends from finite local algebras to an equivalence of algebraic local algebras.  For the reverse
map, an arbitrary original region is enlarged to the expansion of its finite block hull; an
original region need not itself be the expansion of a blocked region.

This file concerns the algebraic local algebra only.  It does not extend blocking to the
quasi-local completion or transport translations, propagation conditions, or quantum cellular
automata.

## Main definitions

* `SpinChain.blockHull` — the finite set of blocks meeting an original finite region.
* `SpinChain.algebraicLocalBlocking` — site blocking as an algebraic-local star-algebra
  equivalence.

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

/-- The finite set of blocks that meet an original finite region. -/
def blockHull (L : ℕ) [NeZero L] (Δ : Finset ℤ) : Finset ℤ :=
  Δ.image fun z ↦ (Int.divModEquiv L z).1

/-- An original region is contained in the expansion of its block hull. -/
lemma subset_expandedRegion_blockHull (L : ℕ) [NeZero L] (Δ : Finset ℤ) :
    Δ ⊆ expandedRegion L (blockHull L Δ) := by
  intro z hz
  rw [mem_expandedRegion]
  exact Finset.mem_image.mpr ⟨z, hz, rfl⟩

/-- Taking the block hull is monotone. -/
lemma blockHull_mono {L : ℕ} [NeZero L] {Δ Θ : Finset ℤ} (h : Δ ⊆ Θ) :
    blockHull L Δ ⊆ blockHull L Θ :=
  Finset.image_mono _ h

/-- The block hull of an expanded blocked region is the original blocked region. -/
@[simp]
lemma blockHull_expandedRegion (L : ℕ) [NeZero L] (Λ : Finset ℤ) :
    blockHull L (expandedRegion L Λ) = Λ := by
  ext x
  simp only [blockHull, Finset.mem_image, mem_expandedRegion]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ha
  · intro hx
    refine ⟨(Int.divModEquiv L).symm (x, 0), ?_, ?_⟩
    · simpa only [Equiv.apply_symm_apply] using hx
    · exact congrArg Prod.fst ((Int.divModEquiv L).apply_symm_apply (x, 0))

/-- A word on a block as a configuration of the sites of the block. -/
private def blockWordEquiv (α : Type*) (L : ℕ) [NeZero L] (x : ℤ) :
    (Fin L → α) ≃ ((z : {z // (Int.divModEquiv L z).1 = x}) → α) where
  toFun f z := f (Int.divModEquiv L z).2
  invFun g r := g ⟨(Int.divModEquiv L).symm (x, r),
    congrArg Prod.fst ((Int.divModEquiv L).apply_symm_apply (x, r))⟩
  left_inv f := funext fun r ↦
    congrArg (fun s ↦ f s.2) ((Int.divModEquiv L).apply_symm_apply (x, r))
  right_inv g := funext fun ⟨z, hz⟩ ↦ congrArg g <| Subtype.ext <| by
    subst hz; exact (Int.divModEquiv L).symm_apply_apply z

private lemma localBlocking_eq_fiberLocalEquiv (α : Type*) [Fintype α] [DecidableEq α] (L : ℕ)
    [NeZero L] (Λ : Finset ℤ) :
    localBlocking α L Λ = fiberLocalEquiv (X := fun _ ↦ Fin L → α) (Y := fun _ ↦ α)
      (blockWordEquiv α L) (mem_expandedRegion L Λ) :=
  congrArg (CStarMatrix.reindexₐ ℂ ℂ) (Equiv.ext fun _ ↦ rfl)

/-- Finite-region blocking commutes with canonical local inclusions. -/
lemma localBlocking_localInclusion {α : Type*} [Fintype α] [DecidableEq α] {L : ℕ} [NeZero L]
    {Λ Γ : Finset ℤ} (h : Λ ⊆ Γ) (A : LocalAlgebra (Fin L → α) Λ) :
    localBlocking α L Γ (localInclusion h A) =
      localInclusion (expandedRegion_mono h) (localBlocking α L Λ A) := by
  rw [localBlocking_eq_fiberLocalEquiv, localBlocking_eq_fiberLocalEquiv]
  exact fiberLocalEquiv_localInclusion _ _ _ h _ A

/-- Blocking consecutive groups of `L` sites gives an equivalence between the blocked and
original algebraic local algebras.

This is the site-grouping operation used in Cirac--Perez-Garcia--Schuch--Verstraete,
arXiv:1703.09188, Appendix, lines 2308 and 2313--2320. -/
noncomputable def algebraicLocalBlocking (α : Type*) [Fintype α] [DecidableEq α] [Nonempty α]
    (L : ℕ) [NeZero L] :
    AlgebraicLocalAlgebra (Fin L → α) ≃⋆ₐ[ℂ] AlgebraicLocalAlgebra α :=
  algebraicEquivOfLocal (localBlocking α L) (fun _ _ ↦ expandedRegion_mono)
    (fun _ _ ↦ localBlocking_localInclusion) fun Δ ↦ ⟨_, subset_expandedRegion_blockHull L Δ⟩

/-- Algebraic-local blocking sends a finite blocked representative to its expanded original
representative. -/
lemma algebraicLocalBlocking_localObservable (α : Type*) [Fintype α] [DecidableEq α]
    [Nonempty α] (L : ℕ) [NeZero L] (Λ : Finset ℤ) (A : LocalAlgebra (Fin L → α) Λ) :
    algebraicLocalBlocking α L (localObservable _ Λ A) =
      localObservable α (expandedRegion L Λ) (localBlocking α L Λ A) := rfl

/-- Inverse algebraic-local blocking enlarges an arbitrary original finite region to its block hull
and then applies inverse finite blocking. -/
lemma algebraicLocalBlocking_symm_localObservable (α : Type*) [Fintype α] [DecidableEq α]
    [Nonempty α] (L : ℕ) [NeZero L] (Δ : Finset ℤ) (A : LocalAlgebra α Δ) :
    (algebraicLocalBlocking α L).symm (localObservable α Δ A) =
      localObservable (Fin L → α) (blockHull L Δ)
        ((localBlocking α L (blockHull L Δ)).symm
          (localInclusion (subset_expandedRegion_blockHull L Δ) A)) := by
  rw [StarAlgEquiv.symm_apply_eq, algebraicLocalBlocking_localObservable,
    StarAlgEquiv.apply_symm_apply]
  exact (localObservable_localInclusion (fun _ ↦ α) _ A).symm

/-- On an expanded region, inverse algebraic-local blocking has the exact inverse finite-blocking
formula, with no block-hull enlargement remaining. -/
lemma algebraicLocalBlocking_symm_localObservable_expandedRegion
    (α : Type*) [Fintype α] [DecidableEq α] [Nonempty α] (L : ℕ) [NeZero L] (Λ : Finset ℤ)
    (A : LocalAlgebra α (expandedRegion L Λ)) :
    (algebraicLocalBlocking α L).symm (localObservable α (expandedRegion L Λ) A) =
      localObservable (Fin L → α) Λ ((localBlocking α L Λ).symm A) := by
  rw [StarAlgEquiv.symm_apply_eq, algebraicLocalBlocking_localObservable,
    StarAlgEquiv.apply_symm_apply]

/-- Algebraic-local blocking preserves the operator norm. -/
lemma algebraicLocalBlocking_norm (α : Type*) [Fintype α] [DecidableEq α] [Nonempty α]
    (L : ℕ) [NeZero L] (A : AlgebraicLocalAlgebra (Fin L → α)) :
    ‖algebraicLocalBlocking α L A‖ = ‖A‖ := by
  induction A using DirectLimit.induction with
  | _ Λ A =>
      change ‖algebraicLocalBlocking α L (localObservable _ Λ A)‖ =
        ‖localObservable _ Λ A‖
      rw [algebraicLocalBlocking_localObservable, norm_localObservable,
        localBlocking_norm, norm_localObservable]

/-- Algebraic-local blocking is an operator-norm isometry. -/
lemma algebraicLocalBlocking_isometry (α : Type*) [Fintype α] [DecidableEq α] [Nonempty α]
    (L : ℕ) [NeZero L] :
    Isometry (algebraicLocalBlocking α L) := by
  exact AddMonoidHomClass.isometry_of_norm (algebraicLocalBlocking α L)
    (algebraicLocalBlocking_norm α L)

/-- Inverse algebraic-local blocking is an operator-norm isometry. -/
lemma algebraicLocalBlocking_symm_isometry (α : Type*) [Fintype α] [DecidableEq α] [Nonempty α]
    (L : ℕ) [NeZero L] :
    Isometry ((algebraicLocalBlocking α L).symm) :=
  (algebraicLocalBlocking_isometry α L).right_inv
    (algebraicLocalBlocking α L).apply_symm_apply

end SpinChain
