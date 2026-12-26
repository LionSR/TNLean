/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Operator.Fusion.CompleteZipperFusion
import QICLean.Algebra.Matrix.KroneckerEmbed
import QICLean.Algebra.MatrixAlgebra.ScalarCommutant
import TNLean.MPS.Operator.Fusion.CompleteZipperFusionSupport

/-!
# Inverse of the printed F-move

The full comparison matrices for the two triple-fusion trees are inverse.
Their fixed-final corners therefore give mutually inverse multiplicity
matrices after the common final bond factor is removed.

Source: arXiv:1511.08090, `AnyonsPEPS.tex`, lines 248--251 and 269--277.

## Normalized trace of the inverse fusion comparison

The inverse multiplicity entry is the normalized trace of the actual
left-analysis/right-synthesis contraction. The proof uses the forward
F-move, its public right-inverse identity, and the full left-tree
biorthogonality equation. It does not unfold the choice of an inverse
matrix or use a private fixed-final comparison theorem.

This contraction has the analysis orientation of GLM23's fusion symbol:
left-tree multiplicities are rows and right-tree multiplicities are columns.

### References

* arXiv:1511.08090, `Fmove`, lines 248--251, and the fixed-final argument
  at lines 252--277.
* Garre-Rubio--Lootens--Molnár, arXiv:2203.12563v3, `Fsymbolsdef` and
  `coupledpent`; the index correction is recorded in
  `docs/paper-gaps/glm23_multiplicity_l_indices.tex`.
-/

@[expose] public section

section

open scoped Matrix BigOperators Kronecker
open Matrix

namespace MPOTensor.CompleteZipperFusionFamily

universe u v

variable {Λ : Type u} [Fintype Λ] [DecidableEq Λ]
variable {α : Type v} [Fintype α] [DecidableEq α]
variable (Fus : CompleteZipperFusionFamily Λ α)

private theorem leftLetter_mul_fullInverse (a b c : Λ) (i k : α) :
    Fus.leftTripleDirectSumLetter a b c i k * Fus.fullInversePrintedFMatrix a b c =
      Fus.fullInversePrintedFMatrix a b c * Fus.rightTripleDirectSumLetter a b c i k := by
  rw [← Matrix.one_mul (Fus.leftTripleDirectSumLetter a b c i k),
    ← Fus.fullInversePrintedFMatrix_mul_fullPrintedFMatrix, Matrix.mul_assoc _ _
      (Fus.leftTripleDirectSumLetter a b c i k),
    ← Fus.rightTripleDirectSumLetter_mul_fullPrintedFMatrix, Matrix.mul_assoc, Matrix.mul_assoc,
    Fus.fullPrintedFMatrix_mul_fullInversePrintedFMatrix, Matrix.mul_one]

theorem exists_inverseCorner_eq_kronecker_one (a b c d : Λ) :
    ∃ G : Matrix (Fus.LeftTripleMultiplicity a b c d)
        (Fus.RightTripleMultiplicity a b c d) ℂ,
      (Fus.fullInversePrintedFMatrix a b c).submatrix
          (Fus.leftFinalRow a b c d) (Fus.rightFinalRow a b c d) =
        G ⊗ₖ (1 : Matrix (Fin (Fus.bondDim d)) (Fin (Fus.bondDim d)) ℂ) := by
  apply Matrix.exists_eq_kronecker_one_of_intertwines_span_eq_top
    (Fus.tensor d)
    ((Fus.fullInversePrintedFMatrix a b c).submatrix
      (Fus.leftFinalRow a b c d) (Fus.rightFinalRow a b c d))
    (Fus.tensor_injective d).span_eq_top
  rintro ⟨i, k⟩
  funext ⟨m, x⟩ ⟨n, y⟩
  have h := congrFun₂ (Fus.leftLetter_mul_fullInverse a b c i k) ⟨d, m, x⟩ ⟨d, n, y⟩
  rw [leftTripleDirectSumLetter, rightTripleDirectSumLetter, blockLetter_mul_apply,
    mul_blockLetter_apply] at h
  simpa [leftFinalRow, rightFinalRow, Matrix.submatrix_apply, Matrix.mul_apply,
    Fintype.sum_prod_type, Matrix.one_apply] using h

/-- The multiplicity matrix in the opposite orientation, obtained from the
fixed-final corner of $L_d^+R_d$. -/
noncomputable def inversePrintedFMatrix (a b c d : Λ) :
    Matrix (Fus.LeftTripleMultiplicity a b c d)
      (Fus.RightTripleMultiplicity a b c d) ℂ :=
  Classical.choose (Fus.exists_inverseCorner_eq_kronecker_one a b c d)

private theorem leftTripleAnalysis_mul_rightTripleSynthesis (a b c d : Λ) :
    Fus.leftTripleAnalysis a b c d * Fus.rightTripleSynthesis a b c d =
      Fus.inversePrintedFMatrix a b c d ⊗ₖ
        (1 : Matrix (Fin (Fus.bondDim d)) (Fin (Fus.bondDim d)) ℂ) :=
  Classical.choose_spec (Fus.exists_inverseCorner_eq_kronecker_one a b c d)

/-- The printed matrix followed by the opposite comparison is the identity. -/
theorem printedFMatrix_mul_inversePrintedFMatrix (a b c d : Λ) :
    Fus.printedFMatrix a b c d * Fus.inversePrintedFMatrix a b c d = 1 := by
  apply Matrix.mul_eq_one_of_kronecker_one (Fus.bondDim_pos d)
  rw [← Fus.printedFMatrixAmplified_eq_kronecker_one,
    ← Fus.leftTripleAnalysis_mul_rightTripleSynthesis]
  ext x y
  have h := congrFun₂ (Fus.fullPrintedFMatrix_mul_fullInversePrintedFMatrix a b c) ⟨d, x⟩ ⟨d, y⟩
  rw [Matrix.mul_apply, Fintype.sum_sigma, Finset.sum_eq_single d (fun e _ hed ↦
    Finset.sum_eq_zero fun q _ ↦ ?_) fun hd ↦ absurd (Finset.mem_univ d) hd] at h
  · exact Eq.trans h (by simp [Matrix.one_apply])
  · rw [show Fus.fullPrintedFMatrix a b c ⟨d, x⟩ ⟨e, q⟩ = 0 from
      congrFun₂ (Fus.fullPrintedFMatrix_finalSector_eq_zero a b c d e hed.symm) x q, zero_mul]

/-- The opposite comparison followed by the printed matrix is the identity. -/
theorem inversePrintedFMatrix_mul_printedFMatrix (a b c d : Λ) :
    Fus.inversePrintedFMatrix a b c d * Fus.printedFMatrix a b c d = 1 := by
  apply Matrix.mul_eq_one_of_kronecker_one (Fus.bondDim_pos d)
  rw [← Fus.leftTripleAnalysis_mul_rightTripleSynthesis, Matrix.mul_assoc,
    Fus.rightTripleSynthesis_mul_printedFMatrix]
  ext x y
  have h := congrFun₂ (Fus.leftTripleAnalysisFull_mul_synthesis a b c) ⟨d, x⟩ ⟨d, y⟩
  simpa [Matrix.mul_apply, leftTripleAnalysisFull, leftTripleSynthesisFull,
    Matrix.one_apply] using h

end MPOTensor.CompleteZipperFusionFamily

end

section

open scoped Matrix BigOperators Kronecker

namespace MPOTensor.CompleteZipperFusionFamily

universe u v

variable {Λ : Type u} [Fintype Λ] [DecidableEq Λ]
  {α : Type v} [Fintype α] [DecidableEq α]
  (Fus : CompleteZipperFusionFamily Λ α)

/-- A fixed left/right pair of multiplicities in the inverse tree
comparison gives the inverse coefficient times the final bond identity. -/
theorem leftTripleAnalysis_mul_rightTripleSynthesis_eq_smul_one
    (a b c d : Λ) (t : Fus.LeftTripleMultiplicity a b c d)
    (q : Fus.RightTripleMultiplicity a b c d) :
    (Fus.leftTripleAnalysis a b c d).submatrix (fun z ↦ (t, z)) id *
        (Fus.rightTripleSynthesis a b c d).submatrix id (fun z ↦ (q, z)) =
      Fus.inversePrintedFMatrix a b c d t q •
        (1 : Matrix (Fin (Fus.bondDim d)) (Fin (Fus.bondDim d)) ℂ) := by
  ext z w
  exact congrFun₂ (Fus.leftTripleAnalysis_mul_rightTripleSynthesis a b c d) (t, z) (q, w)

/-- The normalized trace recovers an inverse multiplicity entry from the
left-analysis/right-synthesis contraction. Positivity of the final bond
dimension is part of the complete zipper family. -/
theorem inversePrintedFMatrix_eq_inv_dim_mul_trace
    (a b c d : Λ) (t : Fus.LeftTripleMultiplicity a b c d)
    (q : Fus.RightTripleMultiplicity a b c d) :
    Fus.inversePrintedFMatrix a b c d t q = (Fus.bondDim d : ℂ)⁻¹ *
      Matrix.trace ((Fus.leftTripleAnalysis a b c d).submatrix (fun z ↦ (t, z)) id *
        (Fus.rightTripleSynthesis a b c d).submatrix id (fun z ↦ (q, z))) := by
  rw [Fus.leftTripleAnalysis_mul_rightTripleSynthesis_eq_smul_one,
    Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul,
    mul_comm (Fus.inversePrintedFMatrix a b c d t q), ← mul_assoc,
    inv_mul_cancel₀ (by exact_mod_cast (Fus.bondDim_pos d).ne'), one_mul]

end MPOTensor.CompleteZipperFusionFamily

end
