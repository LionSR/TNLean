/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Injectivity.Boundary.RegularBoundaryProduct
import QICLean.Channel.Entanglement.TransposeDepolarizingSeparable
import QICLean.Algebra.Matrix.MatrixAux

/-!
# Separability of the symmetric part of an irrep block

Write `Eᵢⱼ` for the regular matrix units in a simple summand. Although these
need not be adjoint in the supplied basis, right multiplication by
`T = ∑ᵢⱼ Eᵢⱼ Eᵢⱼ†` makes the map `A ↦ ∑ᵢⱼ Aᵢⱼ Eᵢⱼ T` positive. Indeed
`Eᵢⱼ T = ∑ₖ Eᵢₖ Eⱼₖ†`. Apply this map to both legs of QICLean's separable
`I + SWAP`, then remove the weights on their supports.

## References

* M. and P. Horodecki, arXiv:quant-ph/9708015 (isotropic states).
* `docs/new-results/regular-boundary.md`.
-/

@[expose] public section

noncomputable section

open Matrix PermutationRepresentation Finset
open scoped Kronecker ComplexOrder MatrixOrder

namespace TNLean.PEPS.RegularBoundary

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] (l : IrrepLabel G)

private abbrev unitOp := matrixUnitOp (regular G) l

private def weight : Matrix G G ℂ :=
  ∑ i, ∑ j, unitOp l i j * (unitOp l i j)ᴴ

private theorem weight_psd : (weight l).PosSemidef :=
  posSemidef_sum _ fun _ _ => posSemidef_sum _ fun _ _ => posSemidef_self_mul_conjTranspose _

private theorem unit_mul_weight (i j : Fin l.dim) :
    unitOp l i j * weight l = ∑ k, unitOp l i k * (unitOp l j k)ᴴ := by
  rw [weight, Finset.mul_sum, sum_eq_single j]
  · simp only [Finset.mul_sum, ← Matrix.mul_assoc, unitOp, matrixUnitOp_mul_matrixUnitOp_self]
  · intro k _ hk
    simp [Finset.mul_sum, ← Matrix.mul_assoc, unitOp, matrixUnitOp_mul_matrixUnitOp, hk.symm]
  · simp

private theorem weight_support :
    (weight_psd l).supportProj * labelProj (regular G) l = labelProj (regular G) l := by
  let R := 1 - (weight_psd l).supportProj
  have hr : R * weight l = 0 := (weight_psd l).isHermitian.one_sub_supportProj_mul_self
  have he : ∑ ij : Fin l.dim × Fin l.dim,
      (R * unitOp l ij.1 ij.2) * (R * unitOp l ij.1 ij.2)ᴴ = 0 := by
    rw [Fintype.sum_prod_type, ← Matrix.zero_mul Rᴴ, ← hr]
    simp only [weight, Finset.mul_sum, Finset.sum_mul, conjTranspose_mul, Matrix.mul_assoc]
  have hz : R * labelProj (regular G) l = 0 := by
    rw [← sum_matrixUnitOp_diag, Finset.mul_sum]
    exact sum_eq_zero fun i _ => eq_zero_of_sum_mul_conjTranspose_eq_zero _ he (i, i)
  unfold R at hz
  rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at hz
  exact hz.symm

private def liftBlock (A : Matrix (Fin l.dim) (Fin l.dim) ℂ) : Matrix G G ℂ :=
  ∑ i, ∑ j, A i j • unitOp l i j

private theorem sum_rotate {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
    (f : I → J → K → ℂ) : ∑ i, ∑ j, ∑ k, f i j k = ∑ k, ∑ i, ∑ j, f i j k := by
  conv_lhs =>
    arg 2
    ext
    rw [sum_comm]
  rw [sum_comm]

private theorem liftBlock_positive {A : Matrix (Fin l.dim) (Fin l.dim) ℂ}
    (ha : A.PosSemidef) : (liftBlock l A * weight l).PosSemidef := by
  let V (k : Fin l.dim) (x : G) := Matrix.of fun y i => unitOp l i k y x
  have h : liftBlock l A * weight l = ∑ k, ∑ x, V k x * A * (V k x)ᴴ := by
    simp only [liftBlock, Finset.sum_mul, Matrix.smul_mul, unit_mul_weight, Finset.smul_sum]
    ext y z
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
      conjTranspose_apply, V, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
    rw [sum_rotate]
    refine sum_congr rfl fun k _ => ?_
    rw [sum_rotate]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring
  rw [h]
  exact posSemidef_sum _ fun k _ => posSemidef_sum _ fun x _ =>
    ha.mul_mul_conjTranspose_same (V k x)

/-- Transport the positive product expansion of the ordinary symmetric projector
to the algebraic matrix units. -/
private theorem liftBlock_symmetric {ι : Type} [Fintype ι]
    (A B : ι → Matrix (Fin l.dim) (Fin l.dim) ℂ)
    (he : (1 : Matrix (Fin l.dim × Fin l.dim) (Fin l.dim × Fin l.dim) ℂ) + swapMatrix l.dim =
      ∑ r, A r ⊗ₖ B r) :
    sector l + flipOp l = ∑ r, liftBlock l (A r) ⊗ₖ liftBlock l (B r) := by
  ext ⟨x, y⟩ ⟨z, t⟩
  let C := fun (M : Matrix (Fin l.dim × Fin l.dim) (Fin l.dim × Fin l.dim) ℂ) =>
    ∑ i, ∑ j, ∑ k, ∑ s, M (i, k) (j, s) * unitOp l i j x z * unitOp l k s y t
  have hc : C (1 + swapMatrix l.dim) = (sector l + flipOp l) (x, y) (z, t) := by
    simp only [C, Matrix.add_apply, Matrix.one_apply, Prod.mk.injEq, swapMatrix_apply,
      add_mul, ite_and, ite_mul, zero_mul, one_mul, sum_add_distrib, sum_ite_eq, sum_ite_eq',
      mem_univ, ite_true, flipOp, sector, ← sum_matrixUnitOp_diag, Matrix.sum_apply,
      kroneckerMap_apply, Finset.mul_sum, Finset.sum_mul, unitOp, sum_ite_irrel, sum_const_zero]
    rw [sum_comm]
  rw [← hc, he]
  simp only [C, liftBlock, Matrix.sum_apply, kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.mul_sum, Finset.sum_mul]
  conv_lhs =>
    arg 2
    ext
    arg 2
    ext
    rw [sum_rotate]
  rw [sum_rotate]
  refine sum_congr rfl fun r _ => ?_
  rw [sum_rotate]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_rotate]
  exact sum_congr rfl fun s _ => sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

/-- Twice the symmetric projector in each matching block is separable. -/
theorem separable_sector_add_flipOp : separable (sector l + flipOp l) := by
  have hp := weight_psd l
  have hP : (sector l).IsHermitian := (sector_projection l).isSelfAdjoint
  apply separable_of_weighted hp hp (hP.add (flipOp_hermitian l))
  · have hs : (hp.supportProj ⊗ₖ hp.supportProj) * sector l = sector l := by
      rw [sector, ← mul_kronecker_mul, weight_support]
    rw [Matrix.mul_add, hs, ← sector_mul_flipOp, ← Matrix.mul_assoc, hs]
  · obtain ⟨ι, _, A, B, h, he⟩ := isSeparable_one_add_swapMatrix (d := l.dim)
    rw [liftBlock_symmetric l A B he, Finset.sum_mul]
    apply separable_sum
    intro i
    rw [← mul_kronecker_mul]
    exact separable_prod (liftBlock_positive l (h i).1) (liftBlock_positive l (h i).2)

end TNLean.PEPS.RegularBoundary
