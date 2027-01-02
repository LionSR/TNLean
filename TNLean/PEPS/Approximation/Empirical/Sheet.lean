/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Empirical.GroundColumn
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Reading one physical letter from a folded alphabet

Let every site carry an original letter and some auxiliary labels,
packed by any bijection. A first-letter test on the folded alphabet
acts independently in each slice of the auxiliary labels.
-/

@[expose] public section

open Matrix ManyBody

namespace TNLean.PEPS.Approximation.Empirical.Sheet

variable {W Z : Type} [Fintype W] [DecidableEq W] [DecidableEq Z]
  {d q : ℕ} (e : Fin q × Z ≃ Fin d)

open scoped Kronecker

/-- Encode two configurations site by site. -/
def words (W : Type) : (W → Fin q) × (W → Z) ≃ (W → Fin d) :=
  (Equiv.arrowProdEquivProdArrow W (fun _ ↦ Fin q) (fun _ ↦ Z)).symm.trans
    (Equiv.piCongrRight fun _ ↦ e)

/-- Extend an observable by the identity on the additional letters. -/
noncomputable def extend (A : Matrix (W → Fin q) (W → Fin q) ℂ) :
    Matrix (W → Fin d) (W → Fin d) ℂ :=
  reindex (words e W) (words e W) (A ⊗ₖ (1 : Matrix (W → Z) (W → Z) ℂ))

omit [DecidableEq W] in
theorem extend_apply (A : Matrix (W → Fin q) (W → Fin q) ℂ)
    (x y : W → Fin q) (z t : W → Z) :
    extend e A (words e W (x, z)) (words e W (y, t)) =
      if z = t then A x y else 0 := by
  simp only [extend, reindex_apply, submatrix_apply, Equiv.symm_apply_apply, kronecker_apply,
    Matrix.one_apply, mul_ite, mul_one, mul_zero]

theorem extend_projection [Finite Z] {A : Matrix (W → Fin q) (W → Fin q) ℂ}
    (hA : IsStarProjection A) : IsStarProjection (extend e A) := by
  let := Fintype.ofFinite Z
  constructor
  · unfold IsIdempotentElem extend
    rw [← reindex_mul, ← mul_kronecker_mul, hA.isIdempotentElem.eq, one_mul]
  · apply IsHermitian.isSelfAdjoint
    apply IsHermitian.reindex
    unfold IsHermitian
    rw [conjTranspose_kronecker, hA.isSelfAdjoint.isHermitian.eq, conjTranspose_one]

omit [DecidableEq W] in
theorem extend_one :
    extend e (1 : Matrix (W → Fin q) (W → Fin q) ℂ) = 1 := by
  rw [extend, one_kronecker_one, reindex_apply, submatrix_one_equiv]

/-- Fix every extra label to the word `z`, retaining the first letter. -/
noncomputable def slice (ψ : EuclideanSpace ℂ (W → Fin d)) (z : W → Z) :
    EuclideanSpace ℂ (W → Fin q) :=
  WithLp.toLp 2 fun x ↦ ψ (words e W (x, z))

omit [DecidableEq Z] in
theorem mass [Fintype Z] (ψ : EuclideanSpace ℂ (W → Fin d)) :
    ∑ z, ‖slice e ψ z‖ ^ 2 = ‖ψ‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, slice]
  rw [← Equiv.sum_comp (words e W), Fintype.sum_prod_type, Finset.sum_comm]

theorem slice_action [Finite Z] (A : Matrix (W → Fin q) (W → Fin q) ℂ)
    (ψ : EuclideanSpace ℂ (W → Fin d)) (z : W → Z) :
    slice e (toEuclideanLin (extend e A) ψ) z = toEuclideanLin A (slice e ψ z) := by
  let := Fintype.ofFinite Z
  ext x
  change ((extend e A) *ᵥ ψ.ofLp) (words e W (x, z)) =
    (A *ᵥ (slice e ψ z).ofLp) x
  rw [mulVec, dotProduct, ← Equiv.sum_comp (words e W), Fintype.sum_prod_type]
  simp only [extend_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true, slice, WithLp.ofLp_toLp, mulVec, dotProduct]

end TNLean.PEPS.Approximation.Empirical.Sheet
