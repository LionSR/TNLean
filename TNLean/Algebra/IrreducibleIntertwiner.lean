/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Algebra.MatrixAlgebra.MatrixFamilyAction
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Schur's lemma for irreducible families of matrices

An intertwiner `X * C i = C' i * X` of two irreducible families of matrices is zero or invertible.

## Main results

* `Matrix.IsIrreducibleAction.eq_zero_or_exists_inverse_of_intertwines`
-/

@[expose] public section

open scoped Matrix

namespace Matrix

/-- **Schur's lemma, first assertion** (*The asymmetric fundamental theorem of matrix product
states*, Lemma 3.1): an intertwiner `X C^i = C'^i X` of two irreducible families is zero or
invertible, and then the dimensions agree. The kernel of `X` is invariant under `C` and its
range under `C'`. -/
theorem IsIrreducibleAction.eq_zero_or_exists_inverse_of_intertwines {ι : Type*} {D D' : ℕ}
    {C : ι → Matrix (Fin D) (Fin D) ℂ} {C' : ι → Matrix (Fin D') (Fin D') ℂ}
    (hC : Matrix.IsIrreducibleAction C)
    (hC' : Matrix.IsIrreducibleAction C') {X : Matrix (Fin D') (Fin D) ℂ}
    (hX : ∀ i, X * C i = C' i * X) :
    X = 0 ∨ ∃ Y : Matrix (Fin D) (Fin D') ℂ, X * Y = 1 ∧ Y * X = 1 ∧ D = D' := by
  by_cases hX0 : X = 0
  · exact Or.inl hX0
  right
  have hker : Matrix.IsInvariantSubmodule C (LinearMap.ker (Matrix.toLin' X)) := by
    intro i v hv
    rw [LinearMap.mem_ker, Matrix.toLin'_apply', Matrix.mulVecLin_apply] at hv ⊢
    rw [Matrix.mulVec_mulVec, hX i, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
  have hran : Matrix.IsInvariantSubmodule C' (LinearMap.range (Matrix.toLin' X)) := by
    rintro i _ ⟨v, rfl⟩
    refine ⟨C i *ᵥ v, ?_⟩
    simp only [Matrix.toLin'_apply', Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hX i]
  have hinj : LinearMap.ker (Matrix.toLin' X) = ⊥ := (hC _ hker).resolve_right fun h =>
    hX0 (Matrix.toLin'.map_eq_zero_iff.1 (LinearMap.ker_eq_top.1 h))
  have hsurj : LinearMap.range (Matrix.toLin' X) = ⊤ := (hC' _ hran).resolve_left fun h =>
    hX0 (Matrix.toLin'.map_eq_zero_iff.1 (LinearMap.range_eq_bot.1 h))
  let e := LinearEquiv.ofBijective (Matrix.toLin' X)
    ⟨LinearMap.ker_eq_bot.1 hinj, LinearMap.range_eq_top.1 hsurj⟩
  refine ⟨LinearMap.toMatrix' (e.symm : (Fin D' → ℂ) →ₗ[ℂ] (Fin D → ℂ)), ?_, ?_, ?_⟩
  · apply Matrix.toLin'.injective
    rw [Matrix.toLin'_apply', Matrix.mulVecLin_mul, LinearMap.mulVecLin_toMatrix',
      Matrix.toLin'_apply', Matrix.mulVecLin_one]
    exact LinearMap.ext fun v => e.apply_symm_apply v
  · apply Matrix.toLin'.injective
    rw [Matrix.toLin'_apply', Matrix.mulVecLin_mul, LinearMap.mulVecLin_toMatrix',
      Matrix.toLin'_apply', Matrix.mulVecLin_one]
    exact LinearMap.ext fun v => e.symm_apply_apply v
  · simpa using e.finrank_eq

end Matrix
