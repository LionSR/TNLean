/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Analysis.FunctionalCalculus.MatrixPolar
public import QICLean.Algebra.Hermitian.OrthogonalProjection

/-!
# The space between two positive boundary matrices

Given positive semidefinite matrices `X,Y`, take isometric coordinates on the range of
`√Y X`. Lifting them through `X` gives a map `R` with `Rᴴ Y R = 1`. Its dual `L = Rᴴ Y`
gives `Y R L X = Y X`. Thus `RL` can be inserted exactly between matrices ending on `Y`
and starting on `X`, even when neither boundary matrix is invertible.

## References

Inamura, arXiv:2602.12053v3, §V.B. This is an auxiliary matrix lemma.
-/

@[expose] public section

open scoped Matrix MatrixOrder ComplexOrder
open Matrix

namespace MPOTensor

variable {D r : ℕ} {X Y : Matrix (Fin D) (Fin D) ℂ}

/-- Coordinates on the range of a matrix, with a chosen lift of every coordinate. -/
private theorem existsFrame (M : Matrix (Fin D) (Fin D) ℂ) :
    ∃ (r : ℕ) (U : Matrix (Fin D) (Fin r) ℂ),
      (M * U)ᴴ * (M * U) = 1 ∧ M * U * (M * U)ᴴ * M = M := by
  have hP : IsOrthogonalProjection M.polarSupport :=
    ⟨isHermitian_polarSupport M, polarSupport_mul_polarSupport M⟩
  obtain ⟨r, V, hV, hPV⟩ := hP.exists_range_isometry
  have h : M.polarSupport * V = V := by rw [← hPV, Matrix.mul_assoc, hV, Matrix.mul_one]
  refine ⟨r, M.polarPosInv * V, ?_, ?_⟩
  · rw [← Matrix.mul_assoc M M.polarPosInv, ← polarIso, conjTranspose_mul,
      Matrix.mul_assoc,
      ← Matrix.mul_assoc _ M.polarIso, conjTranspose_polarIso_mul_polarIso, h, hV]
  · have hM : M.polarIsoᴴ * M = M.polarPos := by
      calc
        _ = M.polarIsoᴴ * (M.polarIso * M.polarPos) := by rw [polarIso_mul_polarPos]
        _ = _ := by rw [← Matrix.mul_assoc, conjTranspose_polarIso_mul_polarIso,
          polarSupport_mul_polarPos]
    rw [← Matrix.mul_assoc M M.polarPosInv, ← polarIso, conjTranspose_mul,
      Matrix.mul_assoc,
      Matrix.mul_assoc, Matrix.mul_assoc, hM, ← Matrix.mul_assoc V, hPV,
      polarSupport_mul_polarPos, polarIso_mul_polarPos]

/-- A compression of a positive semidefinite form is definite if the compressed
row map has a right inverse through the form. -/
private theorem posDef_compression (hX : X.PosSemidef)
    {L : Matrix (Fin r) (Fin D) ℂ} {U : Matrix (Fin D) (Fin r) ℂ}
    (h : L * X * U = 1) : (L * X * Lᴴ).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos (hX.mul_mul_conjTranspose_same L).isHermitian
    fun v hv => lt_of_le_of_ne' ((hX.mul_mul_conjTranspose_same L).dotProduct_mulVec_nonneg v) ?_
  intro hz
  have he : X *ᵥ Lᴴ *ᵥ v = 0 := by
    apply hX.dotProduct_mulVec_zero_iff.mp
    rw [star_mulVec, conjTranspose_conjTranspose, ← dotProduct_mulVec, mulVec_mulVec,
      mulVec_mulVec]
    exact hz
  have h' := congrArg Matrix.conjTranspose h
  rw [conjTranspose_mul, conjTranspose_mul, hX.isHermitian.eq, conjTranspose_one] at h'
  apply hv
  calc
    v = (Uᴴ * (X * Lᴴ)) *ᵥ v := by rw [h', one_mulVec]
    _ = 0 := by rw [← mulVec_mulVec, ← mulVec_mulVec, he, mulVec_zero]

/-- A pair of dual coordinates for the common support of two positive semidefinite
forms. No invertibility of either form is required. -/
theorem exists_support_coordinates (hX : X.PosSemidef) (hY : Y.PosSemidef) :
    ∃ (r : ℕ) (U : Matrix (Fin D) (Fin r) ℂ) (L : Matrix (Fin r) (Fin D) ℂ),
      let R := X * U
      L = Rᴴ * Y ∧ L * R = 1 ∧ Y * R * L * X = Y * X ∧ (L * X * Lᴴ).PosDef := by
  let G := CFC.sqrt Y
  have hG : Gᴴ * G = Y := by
    have hs : G.PosSemidef := (CFC.sqrt_nonneg Y).posSemidef
    rw [hs.isHermitian.eq]
    exact CFC.sqrt_mul_sqrt_self Y hY.nonneg
  obtain ⟨r, U, hU, hM⟩ := existsFrame (G * X)
  let R := X * U
  let L := Rᴴ * Y
  rw [Matrix.mul_assoc G X U] at hU hM
  have hLR : L * R = 1 := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Gᴴ, hG,
      ← Matrix.mul_assoc] at hU
    exact hU
  refine ⟨r, U, L, rfl, hLR, ?_, posDef_compression hX (by rw [Matrix.mul_assoc]; exact hLR)⟩
  change Y * R * (Rᴴ * Y) * X = Y * X
  rw [← hG]
  have he := congrArg (fun Z => Gᴴ * Z) hM
  simpa only [R, conjTranspose_mul, Matrix.mul_assoc] using he

end MPOTensor
