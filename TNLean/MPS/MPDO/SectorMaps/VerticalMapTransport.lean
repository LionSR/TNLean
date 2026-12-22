/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.Operator.Product.BlockOp
import TNLean.MPS.MPDO.SectorMaps.VerticalBoundaryContraction

/-!
# Physical maps in vertical canonical coordinates

Appendix C.4 of arXiv:1606.00608 places the one-site tensor and its two-site
blocking in vertical canonical form, then absorbs the two changes of physical
coordinates into the refinement and coarse-graining maps `T` and `S`.  This
file defines those coordinate transports and proves their action on the
bond-matrix contractions of the two vertical canonical forms.

These transported physical maps precede the normalized sector maps
\(R_1,R_2,\widetilde R_1,\widetilde R_2\) in the definitions of
\(\widetilde T\) and \(\widetilde S\).  No fixed-point, sector relabelling, or
unitary block-identification conclusion is assumed here.

## References

* Cirac--Perez-Garcia--Schuch--Verstraete, arXiv:1606.00608,
  Appendix C.4, lines 1955--1979.
-/

open scoped Matrix

noncomputable section

namespace MPOTensor

variable {d D R₁ R₂ : ℕ}

/-- Transport the refinement map `T` from the original one-site and two-site
physical coordinates to the corresponding retained vertical coordinates.

The two-site output is first relabelled from a pair of one-site indices to the
physical index of the two-site blocking of \(M\).

Source: arXiv:1606.00608, Appendix C.4, lines 1955--1979. -/
def transportTToVerticalCoordinates
    (U₁ : Matrix (Fin R₁) (Fin d) ℂ)
    (U₂ : Matrix (Fin R₂) (Fin 2 → Fin d) ℂ)
    (T : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ]
      Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    Matrix (Fin R₁) (Fin R₁) ℂ →ₗ[ℂ] Matrix (Fin R₂) (Fin R₂) ℂ :=
  singleKrausMap U₂ ∘ₗ
    Matrix.equivReindexMap (finTwoArrowEquiv (Fin d)).symm ∘ₗ
      T ∘ₗ singleKrausMap U₁ᴴ

/-- Transport the coarse-graining map `S` from the original two-site and
one-site physical coordinates to the corresponding retained vertical
coordinates.

Source: arXiv:1606.00608, Appendix C.4, lines 1955--1979. -/
def transportSToVerticalCoordinates
    (U₁ : Matrix (Fin R₁) (Fin d) ℂ)
    (U₂ : Matrix (Fin R₂) (Fin 2 → Fin d) ℂ)
    (S : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ →ₗ[ℂ]
      Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin R₂) (Fin R₂) ℂ →ₗ[ℂ] Matrix (Fin R₁) (Fin R₁) ℂ :=
  singleKrausMap U₁ ∘ₗ S ∘ₗ
    Matrix.equivReindexMap (finTwoArrowEquiv (Fin d)) ∘ₗ singleKrausMap U₂ᴴ

/-- Pointwise reindexing form of `physClose1_blockOp_two` written with
`Matrix.equivReindexMap`. -/
theorem physClose1_blockOp_two_eq_physClose2_apply
    (M : MPOTensor d D) (X : Matrix (Fin D) (Fin D) ℂ) :
    Matrix.equivReindexMap (finTwoArrowEquiv (Fin d)) (physClose1 (M.blockOp 2) X) =
      physClose2 M X :=
  physClose1_blockOp_two_reindex M X

/-- Inverse reindexing form of `physClose1_blockOp_two_reindex`. -/
theorem physClose2_eq_physClose1_blockOp_two_apply
    (M : MPOTensor d D) (X : Matrix (Fin D) (Fin D) ℂ) :
    Matrix.equivReindexMap (finTwoArrowEquiv (Fin d)).symm (physClose2 M X) =
      physClose1 (M.blockOp 2) X := by
  rw [← physClose1_blockOp_two_eq_physClose2_apply M X]
  ext x y
  simp [Matrix.equivReindexMap]

/-- After the vertical coordinate changes have been absorbed into `T`, the
refinement identity sends the contracted one-site vertical canonical form to
the contracted two-site vertical canonical form.

After composing with the normalized sector embedding and the sector partial
trace, this is the physical-coordinate identity used to obtain the displayed
formula for \(\widetilde T\).  The composition with those sector maps is in
`TNLean.MPS.MPDO.SectorMaps.VerticalSectorCoordinates`.

Source: arXiv:1606.00608, Appendix C.4, lines 1955--1979. -/
theorem transportTToVerticalCoordinates_contractBondMatrix
    (M : MPOTensor d D)
    (B₁ : MPOTensor D R₁) (B₂ : MPOTensor D R₂)
    (U₁ : Matrix (Fin R₁) (Fin d) ℂ)
    (U₂ : Matrix (Fin R₂) (Fin 2 → Fin d) ℂ)
    (T : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ]
      Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (hReconstruct₁ : ∀ ab, verticalTensor M ab = U₁ᴴ * B₁ ab * U₁)
    (hForward₂ : ∀ ab, U₂ * verticalTensor (M.blockOp 2) ab * U₂ᴴ = B₂ ab)
    (X : Matrix (Fin D) (Fin D) ℂ)
    (hT : T (physClose1 M X) = physClose2 M X) :
    transportTToVerticalCoordinates U₁ U₂ T
        (MPSTensor.contractBondMatrix B₁ X) =
      MPSTensor.contractBondMatrix B₂ X := by
  simp only [transportTToVerticalCoordinates, LinearMap.comp_apply,
    singleKrausMap_apply, Matrix.conjTranspose_conjTranspose]
  rw [← physClose1_eq_of_vertical_reconstruction M B₁ U₁ hReconstruct₁ X]
  rw [hT]
  rw [physClose2_eq_physClose1_blockOp_two_apply]
  exact mul_physClose1_mul_conjTranspose_of_vertical_forward
    (M.blockOp 2) B₂ U₂ hForward₂ X

/-- After the vertical coordinate changes have been absorbed into `S`, the
coarse-graining identity sends the contracted two-site vertical canonical
form to the contracted one-site vertical canonical form.

After composing with the normalized sector embedding and the sector partial
trace, this is the physical-coordinate identity used to obtain the displayed
formula for \(\widetilde S\).  The composition with those sector maps is in
`TNLean.MPS.MPDO.SectorMaps.VerticalSectorCoordinates`.

Source: arXiv:1606.00608, Appendix C.4, lines 1955--1979. -/
theorem transportSToVerticalCoordinates_contractBondMatrix
    (M : MPOTensor d D)
    (B₁ : MPOTensor D R₁) (B₂ : MPOTensor D R₂)
    (U₁ : Matrix (Fin R₁) (Fin d) ℂ)
    (U₂ : Matrix (Fin R₂) (Fin 2 → Fin d) ℂ)
    (S : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ →ₗ[ℂ]
      Matrix (Fin d) (Fin d) ℂ)
    (hForward₁ : ∀ ab, U₁ * verticalTensor M ab * U₁ᴴ = B₁ ab)
    (hReconstruct₂ : ∀ ab,
      verticalTensor (M.blockOp 2) ab = U₂ᴴ * B₂ ab * U₂)
    (X : Matrix (Fin D) (Fin D) ℂ)
    (hS : S (physClose2 M X) = physClose1 M X) :
    transportSToVerticalCoordinates U₁ U₂ S
        (MPSTensor.contractBondMatrix B₂ X) =
      MPSTensor.contractBondMatrix B₁ X := by
  simp only [transportSToVerticalCoordinates, LinearMap.comp_apply,
    singleKrausMap_apply, Matrix.conjTranspose_conjTranspose]
  rw [← physClose1_eq_of_vertical_reconstruction
    (M.blockOp 2) B₂ U₂ hReconstruct₂ X]
  rw [physClose1_blockOp_two_eq_physClose2_apply]
  rw [hS]
  exact mul_physClose1_mul_conjTranspose_of_vertical_forward
    M B₁ U₁ hForward₁ X

end MPOTensor
