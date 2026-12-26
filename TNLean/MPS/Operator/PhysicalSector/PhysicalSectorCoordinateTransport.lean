/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Operator.DensityOperator.PhysicalClosure
public import TNLean.MPS.Operator.PhysicalSector.NeighboringTraceFactorization
public import QICLean.Channel.KrausMap.KrausCPTP
import QICLean.Algebra.Combinatorics.FinSum
import QICLean.Algebra.Unitary.MatrixIsometryEntries

/-!
# Physical-coordinate transport of sector closures

This file identifies the two-site closures in the physical
sector coordinates of Proposition C.7 with unitary congruences of the
corresponding closures in the original physical coordinates.

## References

* [Cirac--Perez-Garcia--Schuch--Verstraete 2017] arXiv:1606.00608,
  Proposition C.7, Appendix C.2, lines 1510--1563, and the twice-applied
  channel observation at lines 1821--1825

**Scope restriction (active physical support compression):** the explicit
`changePhysicalBasis` operation and the two-site closure transport
identities do not appear as standalone constructions in CPSV16.  The source
conjugates the full state by the physical isometry $U$ at lines 1439 and 1582,
then explicitly ignores $U$ in the proof at lines 1519--1521.  This file gives
the formal two-site identities which justify discarding that
basis change.  It is independent of the active factor-support compression.
Recorded in
`docs/paper-gaps/cpsv16_active_physical_support_compression.tex`.
-/

@[expose] public section

open scoped Matrix Kronecker ComplexOrder

namespace MPOTensor.PhysicalSectorFactorization

variable {d D : ℕ} {K : MPOTensor d D} {F : PhysicalSectorFactorization K}

/-- The equivalence between the original physical indices and the finite
encoding of the sector-coordinate indices. -/
noncomputable def physicalFinEquiv
    (F : PhysicalSectorFactorization K) :
    Fin d ≃ Fin (Fintype.card (SectorSiteIndex F)) :=
  F.sectorEquiv.trans F.sectorFinEquiv.symm

/-- The physical isometry with its output index written in the finite
sector-coordinate encoding. -/
noncomputable def physicalCoordinateMatrix
    (F : PhysicalSectorFactorization K) :
    Matrix (Fin (Fintype.card (SectorSiteIndex F))) (Fin d) ℂ :=
  Matrix.reindex F.physicalFinEquiv (Equiv.refl (Fin d)) F.physicalIsometry

theorem physicalIsometry_mul_conjTranspose
    (F : PhysicalSectorFactorization K) :
    F.physicalIsometry * F.physicalIsometryᴴ = 1 :=
  mul_eq_one_comm.mp F.physicalIsometry_isometry

theorem physicalCoordinateMatrix_isometry
    (F : PhysicalSectorFactorization K) :
    F.physicalCoordinateMatrixᴴ * F.physicalCoordinateMatrix = 1 := by
  rw [physicalCoordinateMatrix, Matrix.reindex_apply, Matrix.conjTranspose_submatrix,
    Matrix.submatrix_mul_equiv, F.physicalIsometry_isometry]
  exact Matrix.submatrix_one_equiv _

theorem physicalCoordinateMatrix_coisometry
    (F : PhysicalSectorFactorization K) :
    F.physicalCoordinateMatrix * F.physicalCoordinateMatrixᴴ = 1 := by
  rw [physicalCoordinateMatrix, Matrix.reindex_apply, Matrix.conjTranspose_submatrix,
    Matrix.submatrix_mul_equiv, F.physicalIsometry_mul_conjTranspose]
  exact Matrix.submatrix_one_equiv _

/-- Change the physical coordinates of an MPO tensor by a rectangular matrix. -/
noncomputable def changePhysicalBasis {α β : Type*} [Fintype α]
    (V : Matrix β α ℂ) (M : MPTensor (α × α) (Fin D)) : MPTensor (β × β) (Fin D) :=
  fun (i, j) beta alpha ↦ (V * physicalSlice M beta alpha * Vᴴ) i j

/-- Successive changes of physical coordinates multiply their coordinate
matrices. -/
theorem changePhysicalBasis_changePhysicalBasis
    {α β γ : Type*} [Fintype α] [Fintype β] (U : Matrix γ β ℂ)
    (V : Matrix β α ℂ) (M : MPTensor (α × α) (Fin D)) :
    changePhysicalBasis U (changePhysicalBasis V M) =
      changePhysicalBasis (U * V) M := by
  ext ⟨i, j⟩ beta alpha
  change (U * (V * physicalSlice M beta alpha * Vᴴ) * Uᴴ) i j =
    ((U * V) * physicalSlice M beta alpha * (U * V)ᴴ) i j
  rw [Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- A physical coordinate change commutes with a scalar multiplying every
local MPO matrix. -/
theorem changePhysicalBasis_smul
    {α β : Type*} [Fintype α] (V : Matrix β α ℂ) (c : ℂ) (M : MPTensor (α × α) (Fin D)) :
    changePhysicalBasis V (c • M) = c • changePhysicalBasis V M := by
  ext ⟨i, j⟩ beta alpha
  change (V * (c • physicalSlice M beta alpha) * Vᴴ) i j = _
  rw [Matrix.mul_smul, Matrix.smul_mul]
  rfl

theorem sectorCoordinateTensor_eq_changePhysicalBasis
    (F : PhysicalSectorFactorization K) :
    F.sectorCoordinateTensor = changePhysicalBasis F.physicalCoordinateMatrix K := by
  ext ⟨i, j⟩ beta alpha
  simp [sectorCoordinateTensor_apply, transformedPhysicalSlice,
    changePhysicalBasis, physicalCoordinateMatrix, physicalFinEquiv,
    Matrix.reindex_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]

/-- The two-site product of the physical coordinate matrix. -/
noncomputable def physicalCoordinateMatrixTwo
    (F : PhysicalSectorFactorization K) :
    Matrix
      (Fin (Fintype.card (SectorSiteIndex F)) ×
        Fin (Fintype.card (SectorSiteIndex F)))
      (Fin d × Fin d) ℂ :=
  Matrix.kroneckerMap (· * ·)
    F.physicalCoordinateMatrix F.physicalCoordinateMatrix

theorem physicalCoordinateMatrixTwo_isometry
    (F : PhysicalSectorFactorization K) :
    F.physicalCoordinateMatrixTwoᴴ * F.physicalCoordinateMatrixTwo = 1 := by
  rw [physicalCoordinateMatrixTwo, Matrix.conjTranspose_kronecker,
    ← Matrix.mul_kronecker_mul, F.physicalCoordinateMatrix_isometry]
  exact Matrix.one_kronecker_one

theorem physicalCoordinateMatrixTwo_coisometry
    (F : PhysicalSectorFactorization K) :
    F.physicalCoordinateMatrixTwo * F.physicalCoordinateMatrixTwoᴴ = 1 := by
  rw [physicalCoordinateMatrixTwo, Matrix.conjTranspose_kronecker,
    ← Matrix.mul_kronecker_mul, F.physicalCoordinateMatrix_coisometry]
  exact Matrix.one_kronecker_one

theorem changePhysicalBasis_apply_eq_sum {α β : Type*} [Fintype α]
    (V : Matrix β α ℂ) (M : MPTensor (α × α) (Fin D)) (i j : β) :
    changePhysicalBasis V M (i, j) =
      ∑ p : α × α,
        (V i p.1 * star (V j p.2)) • M (p.1, p.2) := by
  ext beta alpha
  simp only [changePhysicalBasis, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.sum_apply, Fintype.sum_prod_type, physicalSlice]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  ring

/-- The two-site closure transforms by the two-site physical coordinate
matrix. -/
theorem physicalCoordinateMatrixTwo_physClose2
    (F : PhysicalSectorFactorization K) (X : Matrix (Fin D) (Fin D) ℂ) :
    singleKrausMap F.physicalCoordinateMatrixTwo (physClose2 K X) =
      physClose2 F.sectorCoordinateTensor X := by
  rw [F.sectorCoordinateTensor_eq_changePhysicalBasis]
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [physClose2_apply]
  simp_rw [changePhysicalBasis_apply_eq_sum]
  simp only [singleKrausMap_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    physicalCoordinateMatrixTwo, Matrix.kroneckerMap_apply, physClose2_apply,
    Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, star_mul']
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  simp only [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv
    ⟨fun p ↦ ((p.2.2, p.1.2), (p.2.1, p.1.1)), fun p ↦ ((p.2.2, p.1.2), (p.2.1, p.1.1)),
      fun _ ↦ rfl, fun _ ↦ rfl⟩ _ _
    fun _ ↦ by dsimp; ring

theorem physicalCoordinateMatrixTwo_conjTranspose_physClose2
    (F : PhysicalSectorFactorization K) (X : Matrix (Fin D) (Fin D) ℂ) :
    singleKrausMap F.physicalCoordinateMatrixTwoᴴ
        (physClose2 F.sectorCoordinateTensor X) =
      physClose2 K X := by
  rw [← F.physicalCoordinateMatrixTwo_physClose2]
  simp only [singleKrausMap_apply, Matrix.conjTranspose_conjTranspose]
  simp only [← Matrix.mul_assoc, F.physicalCoordinateMatrixTwo_isometry,
    Matrix.one_mul]
  rw [Matrix.mul_assoc, F.physicalCoordinateMatrixTwo_isometry, Matrix.mul_one]

end MPOTensor.PhysicalSectorFactorization
