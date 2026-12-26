/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Algebra.MatrixAlgebra.ScalarCommutant
public import TNLean.MPS.Tensor.DirectSum.SectorDecomposition

/-!
# Virtual compression to a flattened sector block

This file identifies each weighted flattened block of a sector decomposition
as an isometric virtual compression of its block-diagonal tensor.

## Main results

- `MPSTensor.SectorDecomposition.flatBlockInclusion`: the canonical inclusion
  of one flattened block.
- `MPSTensor.SectorDecomposition.flatWeight_smul_flatBasis_eq_compression`:
  compression of the ambient tensor recovers the weighted block.

The construction is the blockwise virtual corner from arXiv:1606.00608,
Section 2.3, equation `II_Aiplusk1`, lines 195--219. Appendix C.2, Case I,
lines 1374--1450 and 1571--1619 is an application.
-/

@[expose] public section

open scoped Matrix

noncomputable section

namespace MPSTensor.SectorDecomposition

variable {α : Type*}

/-- The canonical isometric inclusion of a flattened sector block into the
full virtual space.

Source: arXiv:1606.00608, Section 2.3, equation `II_Aiplusk1`, lines 195--219. -/
def flatBlockInclusion
    (P : SectorDecomposition α) (s : Fin P.totalCopies) :
    Matrix (Fin P.totalDim) (Fin (P.flatDim s)) ℂ :=
  blockInclusion P.flatDim s

/-- The canonical inclusion of a flattened sector block is an isometry.

Source: arXiv:1606.00608, Section 2.3, equation `II_Aiplusk1`, lines 195--219. -/
@[simp]
theorem flatBlockInclusion_isometry
    (P : SectorDecomposition α) (s : Fin P.totalCopies) :
    (P.flatBlockInclusion s)ᴴ * P.flatBlockInclusion s = 1 :=
  blockInclusion_conjTranspose_mul_self P.flatDim s

/-- The range projection of a flattened block inclusion is the reindexed
projection onto that block.

Source: arXiv:1606.00608, Section 2.3, equation `II_Aiplusk1`, lines 195--219. -/
theorem flatBlockInclusion_mul_conjTranspose
    (P : SectorDecomposition α) (s : Fin P.totalCopies) :
    P.flatBlockInclusion s * (P.flatBlockInclusion s)ᴴ =
      Matrix.reindex finSigmaFinEquiv finSigmaFinEquiv
        (Matrix.blockProjection
          (n := fun t : Fin P.totalCopies ↦ Fin (P.flatDim t))
          (R := ℂ) s) := by
  rw [← Matrix.sigmaBlockInclusion_mul_conjTranspose_eq_blockProjection]
  simp only [flatBlockInclusion, blockInclusion, Matrix.reindex_apply,
    Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv]

/-- The flattened block inclusion intertwines the ambient tensor with the
weighted selected block on the right.

Source: arXiv:1606.00608, Section 2.3, equation `II_Aiplusk1`, lines 195--219. -/
theorem toTensor_mul_flatBlockInclusion
    (P : SectorDecomposition α) (s : Fin P.totalCopies) (i : α) :
    P.toTensor i * P.flatBlockInclusion s =
      P.flatBlockInclusion s * (P.flatWeight s • P.flatBasis s i) :=
  toTensorFromBlocks_mul_blockInclusion (α := α) P.flatWeight P.flatBasis s i

/-- The adjoint flattened block inclusion intertwines the ambient tensor with
the weighted selected block on the left.

Source: arXiv:1606.00608, Section 2.3, equation `II_Aiplusk1`, lines 195--219. -/
theorem flatBlockInclusion_conjTranspose_mul_toTensor
    (P : SectorDecomposition α) (s : Fin P.totalCopies) (i : α) :
    (P.flatBlockInclusion s)ᴴ * P.toTensor i =
      (P.flatWeight s • P.flatBasis s i) *
        (P.flatBlockInclusion s)ᴴ :=
  blockInclusion_conjTranspose_mul_toTensorFromBlocks (α := α) P.flatWeight P.flatBasis s i

/-- Compressing the ambient tensor to a flattened sector recovers its exact
weighted block.

Source: arXiv:1606.00608, Section 2.3, equation `II_Aiplusk1`, lines 195--219.
Application context: Appendix C.2, Case I, lines 1571--1619. -/
theorem flatWeight_smul_flatBasis_eq_compression
    (P : SectorDecomposition α) (s : Fin P.totalCopies) (i : α) :
    P.flatWeight s • P.flatBasis s i =
      (P.flatBlockInclusion s)ᴴ * P.toTensor i *
        P.flatBlockInclusion s := by
  symm
  rw [Matrix.mul_assoc, P.toTensor_mul_flatBlockInclusion s i,
    ← Matrix.mul_assoc, P.flatBlockInclusion_isometry s, Matrix.one_mul]

end MPSTensor.SectorDecomposition
