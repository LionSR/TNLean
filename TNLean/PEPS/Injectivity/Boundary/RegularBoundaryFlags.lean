/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Injectivity.Boundary.RegularBoundarySwap
public import QICLean.Algebra.Kronecker.MaximallyEntangled

/-!
# The flags and the maximally entangled irrep projector

Transport matrix units on the first irrep by the dual representation
`Eᵢⱼ ↦ Eⱼᵢᵀ` and on the second by the ordinary representation. The standard
rank-one maximally entangled projector then has trace `d²` on the regular
registers, because each irrep has multiplicity `d`. We verify orthogonality
of the transported projector itself without a star-Wedderburn assumption.

## References

* Moharramipour et al., arXiv:2406.08542, Section IV (dual irrep blocks).
* `docs/new-results/regular-boundary.md`.
-/

@[expose] public section

noncomputable section

open Matrix PermutationRepresentation Finset
open scoped Kronecker

namespace TNLean.PEPS.RegularBoundary

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] (l : IrrepLabel G)

/-- Dual and ordinary irrep flags on the two reference registers. -/
def flag (k : IrrepLabel G) :=
  (labelProj (regular G) l)ᵀ ⊗ₖ labelProj (regular G) k

/-- Matrix-unit embedding on the dual and ordinary irreps. -/
def onIrreps (M : Matrix (Fin l.dim × Fin l.dim) (Fin l.dim × Fin l.dim) ℂ) :=
  ∑ i, ∑ j, ∑ k, ∑ s, M (i, k) (j, s) •
    ((matrixUnitOp (regular G) l j i)ᵀ ⊗ₖ matrixUnitOp (regular G) l k s)

/-- The invariant projector within the matching block. -/
def bellBlock := onIrreps l (omegaProj l.dim)

theorem bellBlock_eq :
    bellBlock l = (l.dim : ℂ)⁻¹ • partialTransposeLeft (flipOp l) := by
  ext ⟨x, y⟩ ⟨z, t⟩
  simp only [bellBlock, onIrreps, omegaProj_apply_ite, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, ite_and, ite_mul, zero_mul, kroneckerMap_apply, transpose_apply,
    sum_ite_eq, mem_univ, ite_true, sum_ite_irrel, sum_const_zero, flipOp,
    partialTransposeLeft_apply, Finset.mul_sum]
  rw [sum_comm]

theorem trace_bellBlock : (bellBlock l).trace = (l.dim : ℂ) ^ 2 := by
  have ht : (partialTransposeLeft (flipOp l)).trace = (flipOp l).trace :=
    sum_congr rfl fun _ _ => rfl
  rw [bellBlock_eq, trace_smul, ht, trace_flipOp, smul_eq_mul]
  have hd : (l.dim : ℂ) ≠ 0 := by exact_mod_cast l.dim_pos.ne'
  field_simp

private theorem undo_flip :
    partialTransposeLeft (flipOp l) =
      ∑ i, ∑ j, (matrixUnitOp (regular G) l j i)ᵀ ⊗ₖ matrixUnitOp (regular G) l i j := by
  ext ⟨x, y⟩ ⟨z, t⟩
  simp only [partialTransposeLeft_apply, flipOp, Matrix.sum_apply, kroneckerMap_apply,
    transpose_apply]
  rw [sum_comm]

/-- The lift of the standard maximally entangled projector is an orthogonal projector. -/
theorem bellBlock_projection : IsStarProjection (bellBlock l) := by
  let M := partialTransposeLeft (flipOp l)
  have he : M * M = (l.dim : ℂ) • M := by
    unfold M
    rw [undo_flip]
    simp only [Finset.sum_mul]
    simp only [Finset.mul_sum, ← mul_kronecker_mul, ← transpose_mul,
      matrixUnitOp_mul_matrixUnitOp]
    rw [Finset.smul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [Nat.cast_smul_eq_nsmul]
    have hc (X : Matrix (G × G) (G × G) ℂ) : l.dim • X = ∑ _j : Fin l.dim, X := by simp
    rw [hc]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_eq_single j]
    · simp
    · intro k _ hk
      simp [hk, Ne.symm hk]
    · simp
  have hh : M.IsHermitian := by
    ext ⟨x, y⟩ ⟨z, t⟩
    exact (flipOp_hermitian l).apply (z, y) (x, t)
  rw [bellBlock_eq]
  constructor
  · change ((l.dim : ℂ)⁻¹ • M) * _ = _
    rw [Matrix.smul_mul, Matrix.mul_smul, he, smul_smul (l.dim : ℂ)⁻¹ (l.dim : ℂ),
      inv_mul_cancel₀ (by exact_mod_cast l.dim_pos.ne'), one_smul]
  · exact hh.smul (by simp [IsSelfAdjoint])

/-- Sum the maximally entangled projectors with their multiplicity spaces. -/
theorem pair_blocks :
    pair G = ∑ k : IrrepLabel G, (Fintype.card G : ℂ)⁻¹ • bellBlock k := by
  apply_fun partialTransposeLeft using
    Function.LeftInverse.injective (g := partialTransposeLeft)
      partialTransposeLeft_partialTransposeLeft
  rw [partialTranspose_pair, kernel_eq_sum, Finset.smul_sum]
  have hr (A : IrrepLabel G → Matrix (G × G) (G × G) ℂ) :
      partialTransposeLeft (∑ i, A i) = ∑ i, partialTransposeLeft (A i) := by
    ext x y
    simp [partialTransposeLeft_apply]
  rw [hr]
  refine sum_congr rfl fun k _ => ?_
  rw [bellBlock_eq, partialTransposeLeft_smul, partialTransposeLeft_smul,
    partialTransposeLeft_partialTransposeLeft, smul_smul, smul_smul, Fintype.card_prod,
    Nat.cast_mul]
  congr 1
  field_simp

private theorem flag_mul_block : flag l l * bellBlock l = bellBlock l := by
  have hm (i j : Fin l.dim) :
      matrixUnitOp (regular G) l i j * labelProj (regular G) l =
        matrixUnitOp (regular G) l i j := by
    rw [matrixUnitOp, (commute_labelProj_groupAlgebraRep (regular G) l (l.matrixUnit i j)).eq.symm]
    exact labelProj_mul_matrixUnitOp _ _ _ _
  simp only [flag, bellBlock_eq, Matrix.mul_smul, undo_flip, Finset.mul_sum,
    ← mul_kronecker_mul, ← transpose_mul, hm, labelProj_mul_matrixUnitOp]

open scoped Classical in
/-- Mismatched dual labels have zero weight and matching labels select their Bell block. -/
theorem flag_mul_pair (k : IrrepLabel G) :
    flag l k * pair G =
      if l = k then (Fintype.card G : ℂ)⁻¹ • bellBlock l else 0 := by
  rw [pair_blocks, Finset.mul_sum, sum_eq_single l]
  · rw [Matrix.mul_smul]
    by_cases h : l = k
    · simp [← h, flag_mul_block]
    · rw [ite_eq_right h, ← flag_mul_block l, ← Matrix.mul_assoc, flag, flag,
        ← mul_kronecker_mul, labelProj_mul_labelProj_of_ne _ (Ne.symm h), kronecker_zero,
        Matrix.zero_mul, smul_zero]
  · intro j _ hj
    rw [Matrix.mul_smul, ← flag_mul_block j, ← Matrix.mul_assoc, flag, flag, ← mul_kronecker_mul,
      ← transpose_mul, labelProj_mul_labelProj_of_ne _ hj, transpose_zero, zero_kronecker,
      Matrix.zero_mul, smul_zero]
  · simp

/-- The squared degree divided by the group order is the probability of the matched flags. -/
theorem flag_probability :
    (flag l l * pair G).trace = (l.dim : ℂ) ^ 2 / Fintype.card G := by
  rw [flag_mul_pair, ite_eq_left rfl, trace_smul, trace_bellBlock, smul_eq_mul, div_eq_inv_mul]

end TNLean.PEPS.RegularBoundary
