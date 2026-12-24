/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Tensor.GroundSpace.GroundSpace
public import TNLean.MPS.Tensor.DirectSum.BlockAssembly
public import QICLean.Algebra.Matrix.MatrixTracePairing
import TNLean.MPS.Tensor.DirectSum.BoundaryDecomposition
import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# Local spaces of block-diagonal tensors

This file identifies the local MPS space \(G_L\) of a block-diagonal tensor with
the linear sum of the corresponding local spaces of its blocks.

## References

* [Perez-Garcia--Verstraete--Wolf--Cirac 2007], Theorem 12,
  proof lines 1430--1434, where
  \(S=\bigoplus_j\mathcal G_L^{A^j}\).
-/

@[expose] public section

open MPTensor

open scoped Matrix BigOperators

namespace MPSTensor

variable {α : Type*} [Fintype α] [DecidableEq α]

namespace BlockSumGroundSpace

omit [DecidableEq α] [Fintype α] in
/-- The boundary parametrization of a block-diagonal tensor is the sum of the block
boundary parametrizations applied to the diagonal boundary blocks. -/
theorem groundSpaceMap_toTensorFromBlocks_eq_sum_diagonalBlock
    {r : ℕ} {dim : Fin r → ℕ}
    (μ : Fin r → ℂ) (A : (j : Fin r) → MPTensor α (Fin (dim j))) (L : ℕ)
    (X : Matrix (Fin (∑ j : Fin r, dim j)) (Fin (∑ j : Fin r, dim j)) ℂ) :
    groundSpaceMap (toTensorFromBlocks (μ := μ) A) L X =
      ∑ j : Fin r, groundSpaceMap (A j) L
        ((μ j) ^ L • Matrix.finSigmaDiagonalBlock X j) := by
  ext σ
  simp only [groundSpaceMap_apply, Finset.sum_apply]
  rw [trace_evalWord_toTensorFromBlocks_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [List.length_ofFn, Matrix.smul_mul, Matrix.mul_smul]

end BlockSumGroundSpace

open BlockSumGroundSpace

omit [DecidableEq α] [Fintype α] in
/-- One block's local space is contained in the local space of the block-diagonal
tensor when that block has nonzero weight.

This is the single-summand direction of the local identity
\[
  G_L\!\left(\bigoplus_k\mu_kA_k\right)=\bigvee_kG_L(A_k).
\] -/
theorem groundSpace_block_le_toTensorFromBlocks [Finite α]
    {r : ℕ} {dim : Fin r → ℕ}
    (μ : Fin r → ℂ) (A : (j : Fin r) → MPTensor α (Fin (dim j)))
    {j : Fin r} (hμj : μ j ≠ 0) (L : ℕ) :
    groundSpace (A j) L ≤ groundSpace (toTensorFromBlocks (μ := μ) A) L := by
  have : Fintype α := Fintype.ofFinite α
  classical
  intro ψ hψ
  rw [groundSpace, LinearMap.mem_range] at hψ
  rcases hψ with ⟨X, rfl⟩
  rw [groundSpace, LinearMap.mem_range]
  let Yσ : Matrix ((k : Fin r) × Fin (dim k)) ((k : Fin r) × Fin (dim k)) ℂ :=
    Matrix.blockDiagonal' fun k : Fin r =>
      if h : k = j then
        (by
          subst k
          exact ((μ j) ^ L)⁻¹ • X)
      else
        0
  refine ⟨(Matrix.reindex finSigmaFinEquiv finSigmaFinEquiv) Yσ, ?_⟩
  ext σ
  rw [groundSpaceMap_toTensorFromBlocks_eq_sum_diagonalBlock]
  rw [Finset.sum_eq_single j]
  · have hpow : (μ j) ^ L ≠ 0 := pow_ne_zero L hμj
    have hdiag :
        Matrix.finSigmaDiagonalBlock
            ((Matrix.reindex finSigmaFinEquiv finSigmaFinEquiv) Yσ) j =
          ((μ j) ^ L)⁻¹ • X := by
      ext a b
      simp [Matrix.finSigmaDiagonalBlock, Yσ]
    rw [hdiag]
    simp only [groundSpaceMap_apply]
    rw [smul_smul, mul_inv_cancel₀ hpow]
    simp
  · intro k _ hkj
    have hdiag :
        Matrix.finSigmaDiagonalBlock
            ((Matrix.reindex finSigmaFinEquiv finSigmaFinEquiv) Yσ) k = 0 := by
      ext a b
      simp [Matrix.finSigmaDiagonalBlock, Yσ, hkj]
    rw [hdiag]
    simp
  · intro hj
    exact (hj (Finset.mem_univ _)).elim

omit [DecidableEq α] [Fintype α] in
/-- The local space of a block-diagonal tensor is the linear sum of the local
spaces of its blocks:
\[
  G_L\!\left(\bigoplus_j \mu_j A_j\right)=\bigvee_j G_L(A_j).
\]

The reverse inclusion uses \(\mu_j\ne0\) to insert
\((\mu_j^L)^{-1}X\) in the \(j\)-th diagonal boundary block.  This is the
local identity \(G_L(B)=S_L\) used in the proof of PGVWC07,
Theorem 12. -/
theorem groundSpace_toTensorFromBlocks_eq_iSup [Finite α]
    {r : ℕ} {dim : Fin r → ℕ}
    (μ : Fin r → ℂ) (A : (j : Fin r) → MPTensor α (Fin (dim j)))
    (hμ : ∀ j : Fin r, μ j ≠ 0) (L : ℕ) :
    groundSpace (toTensorFromBlocks (μ := μ) A) L =
      ⨆ j : Fin r, groundSpace (A j) L := by
  have : Fintype α := Fintype.ofFinite α
  classical
  apply le_antisymm
  · intro ψ hψ
    rw [groundSpace, LinearMap.mem_range] at hψ
    rcases hψ with ⟨X, rfl⟩
    rw [groundSpaceMap_toTensorFromBlocks_eq_sum_diagonalBlock μ A L X]
    apply Submodule.sum_mem
    intro j _
    exact Submodule.mem_iSup_of_mem j
      ⟨(μ j) ^ L • Matrix.finSigmaDiagonalBlock X j, rfl⟩
  · exact iSup_le fun j => groundSpace_block_le_toTensorFromBlocks μ A (hμ j) L

end MPSTensor
