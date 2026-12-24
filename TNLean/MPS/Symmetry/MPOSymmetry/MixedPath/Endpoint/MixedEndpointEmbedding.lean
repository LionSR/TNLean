/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.Endpoint.MixedEndpointSupport
public import QICLean.Algebra.Unitary.MatrixCoordinateInclusion
public import QICLean.Algebra.Combinatorics.FinSum

/-!
# The embedded first endpoint inside the extended local support

The first endpoint tensor is included in the diagonal physical sector of
the mixed interpolation, with all other physical letters zero. Compressing
the unweighted mixed tensor to the first virtual summand recovers this
embedded tensor. Its canonical two-site support is contained in the actual
extended support at parameter zero.

Source: arXiv:2203.12563, Section 5, `defAgamma`, lines 1586–1601 and
1690–1692. This inclusion is one direction of the endpoint parent comparison;
no common kernel or spectral gap is assumed or asserted.
-/

@[expose] public section

open scoped Matrix

namespace MPSTensor
namespace MPOSymmetry

variable {D₀ D₁ : ℕ}

/-- The first endpoint in the common physical space, extended by zero
outside its diagonal physical sector. Source: arXiv:2203.12563,
Section 5, `defAgamma`, lines 1586–1601. -/
def mixedEndpointLeftTensor (A₀ : MPSTensor (D₀ * D₀) D₀) (D₁ : ℕ) :
    MPSTensor ((D₀ + D₁) * (D₀ + D₁)) D₀ := fun p =>
  match finSumFinEquiv.symm (finProdFinEquiv.symm p).1,
      finSumFinEquiv.symm (finProdFinEquiv.symm p).2 with
  | .inl a, .inl b => A₀ (finProdFinEquiv (a, b))
  | _, _ => 0

/-- The virtual first-summand projection is exactly the zero-parameter
weight. Source: arXiv:2203.12563, `defAgamma`, line 1589. -/
theorem coordinateInclusion_first_projection_eq_bondWeight :
    Matrix.coordinateInclusion (Fin.castAddEmb D₁ : Fin D₀ ↪ Fin (D₀ + D₁)) *
      (Matrix.coordinateInclusion (Fin.castAddEmb D₁))ᴴ =
        bondInterpolationMatrix D₀ D₁ 0 := by
  ext i j
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
  cases i <;> cases j <;>
    simp [Matrix.coordinateInclusion, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.castAddEmb_apply, bondInterpolationMatrix, bondInterpolationWeight,
      Matrix.diagonal_apply, eq_comm, Fin.castAdd_ne_natAdd]

/-- Compression to the first virtual block is the actual embedded first
endpoint tensor. Source: arXiv:2203.12563, Section 5,
`defAgamma`, lines 1586–1601. -/
theorem mixedEndpointBase_first_compression
    (A₀ : MPSTensor (D₀ * D₀) D₀) (A₁ : MPSTensor (D₁ * D₁) D₁)
    (p : Fin ((D₀ + D₁) * (D₀ + D₁))) :
    (Matrix.coordinateInclusion (Fin.castAddEmb D₁ : Fin D₀ ↪ Fin (D₀ + D₁)))ᴴ *
      mixedEndpointBase A₀ A₁ p * Matrix.coordinateInclusion (Fin.castAddEmb D₁) =
        mixedEndpointLeftTensor A₀ D₁ p := by
  rw [Matrix.coordinateInclusion_compression]
  ext i j
  simp only [mixedEndpointBase, Matrix.reindex_apply, Matrix.submatrix_apply,
    Fin.castAddEmb_apply, finSumFinEquiv_symm_apply_castAdd]
  unfold mixedEndpointLeftTensor
  cases hrow : finSumFinEquiv.symm (finProdFinEquiv.symm p).1 <;>
    cases hcol : finSumFinEquiv.symm (finProdFinEquiv.symm p).2 <;>
    simp [mixedEndpointLetter, Matrix.fromBlocks]

end MPOSymmetry
end MPSTensor
