/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.ParentHamiltonian.Uncle.UncleVirtualRescaling
public import QICLean.Kraus.Blocking
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Algebra.Module.ModuleTopology
import QICLean.Algebra.Matrix.MatrixReindex

/-!
# The two-block uncle tensor

The regular interpolating tensor below is obtained by multiplying both
virtual off-diagonal blocks of the blocked perturbed tensor by \(\varepsilon^{-1}\).
Its value at zero is the explicit uncle tensor in arXiv:1210.6613,
Theorem `thm:unclehamiltonian`, equation "eq:uncletensor-2site".
-/

@[expose] public section

open scoped Matrix

namespace MPSTensor

/-- Assemble four virtual blocks in the standard finite-index order. -/
noncomputable def uncleBlockMatrix {a b : ℕ}
    (A : Matrix (Fin a) (Fin a) ℂ) (R : Matrix (Fin a) (Fin b) ℂ)
    (L : Matrix (Fin b) (Fin a) ℂ) (B : Matrix (Fin b) (Fin b) ℂ) :
    Matrix (Fin (a + b)) (Fin (a + b)) ℂ :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A R L B)

private theorem uncleBlockMatrix_mul {a b : ℕ}
    (A A' : Matrix (Fin a) (Fin a) ℂ) (R R' : Matrix (Fin a) (Fin b) ℂ)
    (L L' : Matrix (Fin b) (Fin a) ℂ) (B B' : Matrix (Fin b) (Fin b) ℂ) :
    uncleBlockMatrix A R L B * uncleBlockMatrix A' R' L' B' =
      uncleBlockMatrix (A * A' + R * L') (A * R' + R * B')
        (L * A' + B * L') (L * R' + B * B') := by
  change (Matrix.reindexAlgEquiv ℂ ℂ finSumFinEquiv (Matrix.fromBlocks A R L B)) *
    (Matrix.reindexAlgEquiv ℂ ℂ finSumFinEquiv (Matrix.fromBlocks A' R' L' B')) = _
  rw [← map_mul, Matrix.fromBlocks_multiply]
  rfl

/-- The identity has both diagonal identities and vanishing off-diagonal blocks. -/
theorem uncleBlockMatrix_one {a b : ℕ} :
    uncleBlockMatrix (1 : Matrix (Fin a) (Fin a) ℂ) 0 0
      (1 : Matrix (Fin b) (Fin b) ℂ) = 1 := by
  change Matrix.reindexAlgEquiv ℂ ℂ finSumFinEquiv (Matrix.fromBlocks 1 0 0 1) = 1
  rw [Matrix.fromBlocks_one, map_one]

/-- The ordinary trace pairing reads the four uncle boundary blocks in the
opposite order. Source: arXiv:1210.6613, Appendix closure proof, lines 1943–1984. -/
theorem trace_uncleBlockMatrix_mul {a b : ℕ}
    (A C : Matrix (Fin a) (Fin a) ℂ) (R S : Matrix (Fin a) (Fin b) ℂ)
    (L T : Matrix (Fin b) (Fin a) ℂ) (B E : Matrix (Fin b) (Fin b) ℂ) :
    Matrix.trace (uncleBlockMatrix A R L B * uncleBlockMatrix C S T E) =
      Matrix.trace (A * C + R * T) + Matrix.trace (L * S + B * E) := by
  change Matrix.trace
    (Matrix.reindexAlgEquiv ℂ ℂ finSumFinEquiv (Matrix.fromBlocks A R L B) *
      Matrix.reindexAlgEquiv ℂ ℂ finSumFinEquiv (Matrix.fromBlocks C S T E)) = _
  rw [← map_mul, Matrix.fromBlocks_multiply]
  change Matrix.trace (Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks (A * C + R * T) (A * S + R * E)
      (L * C + B * T) (L * S + B * E))) = _
  rw [Matrix.trace_reindex]
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_sum_type,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₂]

private theorem twoBlockVirtualScale_uncleBlockMatrix {a b : ℕ} (z : ℂ)
    (A : Matrix (Fin a) (Fin a) ℂ) (R : Matrix (Fin a) (Fin b) ℂ)
    (L : Matrix (Fin b) (Fin a) ℂ) (B : Matrix (Fin b) (Fin b) ℂ) :
    twoBlockVirtualScale (a := a) z (uncleBlockMatrix A R L B) =
      uncleBlockMatrix A (z • R) (z • L) B := by
  ext i j
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
  cases i <;> cases j <;>
    simp [twoBlockVirtualScale, uncleBlockMatrix, Matrix.reindex_apply,
      Matrix.submatrix_apply]

/-- A general perturbation of a two-block diagonal tensor. -/
noncomputable def twoBlockPerturbation {α : Type*} [Fintype α] [DecidableEq α] {a b : ℕ}
    (A P : MPTensor α (Fin a)) (B Q : MPTensor α (Fin b))
    (R : α → Matrix (Fin a) (Fin b) ℂ)
    (L : α → Matrix (Fin b) (Fin a) ℂ) (ε : ℂ) :
    MPTensor α (Fin (a + b)) := fun i =>
  uncleBlockMatrix (A i + ε • P i) (ε • R i) (ε • L i) (B i + ε • Q i)

/-- The regular two-site tensor obtained after rescaling the off-diagonal
blocks. Its diagonal perturbations disappear at zero. -/
noncomputable def uncleTensorInterpolant {α : Type*} [Fintype α] [DecidableEq α] {a b : ℕ}
    (A P : MPTensor α (Fin a)) (B Q : MPTensor α (Fin b))
    (R : α → Matrix (Fin a) (Fin b) ℂ)
    (L : α → Matrix (Fin b) (Fin a) ℂ) (ε : ℂ) :
    MPTensor (Fin 2 → α) (Fin (a + b)) := fun σ =>
  let i := σ 0
  let j := σ 1
  uncleBlockMatrix
    ((A i + ε • P i) * (A j + ε • P j) + ε ^ 2 • (R i * L j))
    (A i * R j + R i * B j + ε • (P i * R j + R i * Q j))
    (L i * A j + B i * L j + ε • (L i * P j + Q i * L j))
    ((B i + ε • Q i) * (B j + ε • Q j) + ε ^ 2 • (L i * R j))

/-- The explicit two-block uncle tensor. Only the off-diagonal perturbation
blocks survive in this first-order physical limit. -/
noncomputable def uncleTensor {α : Type*} [Fintype α] [DecidableEq α] {a b : ℕ}
    (A : MPTensor α (Fin a)) (B : MPTensor α (Fin b))
    (R : α → Matrix (Fin a) (Fin b) ℂ)
    (L : α → Matrix (Fin b) (Fin a) ℂ) :
    MPTensor (Fin 2 → α) (Fin (a + b)) := fun σ =>
  let i := σ 0
  let j := σ 1
  uncleBlockMatrix (A i * A j) (A i * R j + R i * B j)
    (L i * A j + B i * L j) (B i * B j)

/-- The regular interpolant has the printed uncle tensor as its value at zero. -/
@[simp] theorem uncleTensorInterpolant_zero {α : Type*} [Fintype α] [DecidableEq α] {a b : ℕ}
    (A P : MPTensor α (Fin a)) (B Q : MPTensor α (Fin b))
    (R : α → Matrix (Fin a) (Fin b) ℂ)
    (L : α → Matrix (Fin b) (Fin a) ℂ) :
    uncleTensorInterpolant A P B Q R L 0 = uncleTensor A B R L := by
  funext σ
  simp [uncleTensorInterpolant, uncleTensor]

/-- Away from zero, virtual rescaling of the actual blocked perturbed tensor
is exactly the regular interpolant. This is the printed singular-rescaling
step, with its nonzero-parameter hypothesis explicit. -/
theorem twoBlockVirtualScale_blockTensor {α : Type*} [Fintype α] [DecidableEq α] {a b : ℕ}
    (A P : MPTensor α (Fin a)) (B Q : MPTensor α (Fin b))
    (R : α → Matrix (Fin a) (Fin b) ℂ)
    (L : α → Matrix (Fin b) (Fin a) ℂ) {ε : ℂ} (hε : ε ≠ 0) :
    (fun σ => twoBlockVirtualScale (a := a) ε⁻¹
      (Kraus.block (twoBlockPerturbation A P B Q R L ε) 2 σ)) =
      uncleTensorInterpolant A P B Q R L ε := by
  funext σ
  have hb : Kraus.block (twoBlockPerturbation A P B Q R L ε) 2 σ =
      twoBlockPerturbation A P B Q R L ε (σ 0) *
        twoBlockPerturbation A P B Q R L ε (σ 1) := by
    simp [Kraus.block, List.ofFn_succ]
  rw [hb]
  simp only [twoBlockPerturbation, uncleBlockMatrix_mul,
    twoBlockVirtualScale_uncleBlockMatrix, uncleTensorInterpolant]
  congr 1
  · simp [Matrix.smul_mul, Matrix.mul_smul, smul_smul, pow_two]
  · simp [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_add,
      smul_smul, hε]
    abel
  · simp [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_add,
      smul_smul, hε]
    abel
  · simp [Matrix.smul_mul, Matrix.mul_smul, smul_smul, pow_two, add_comm]

/-- The rescaled two-site interpolant is polynomial, hence continuous,
including at the singular parameter of the original rescaling. -/
theorem continuous_uncleTensorInterpolant {α : Type*} [Fintype α] [DecidableEq α] {a b : ℕ}
    (A P : MPTensor α (Fin a)) (B Q : MPTensor α (Fin b))
    (R : α → Matrix (Fin a) (Fin b) ℂ)
    (L : α → Matrix (Fin b) (Fin a) ℂ) :
    Continuous (uncleTensorInterpolant A P B Q R L) := by
  apply continuous_pi
  intro σ
  simp only [uncleTensorInterpolant, uncleBlockMatrix]
  fun_prop

end MPSTensor
