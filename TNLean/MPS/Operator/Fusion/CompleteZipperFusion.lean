/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Operator.Fusion.CompleteZipperFusionDefs
import TNLean.MPS.Operator.Fusion.CompleteZipperFusionSupport
import QICLean.Algebra.MatrixAlgebra.ScalarCommutant
import TNLean.MPS.Operator.Defs

/-!
# The printed F-move

This file constructs the printed-orientation F-move after the equality of the
left- and right-associated product-MPO supports has been derived from the
source hypotheses.

It also contains the following results.

* `MPOTensor.CompleteZipperFusionFamily.rightTripleAnalysis_mul_leftTripleSynthesis_eq_smul_one`,
  `MPOTensor.CompleteZipperFusionFamily.printedFMatrix_eq_inv_dim_mul_trace`: normalized trace of
  the constructed fusion comparison.
-/

@[expose] public section

open scoped Matrix BigOperators Kronecker

section CompleteZipperFusion

open Matrix

namespace MPOTensor

universe u v

namespace CompleteZipperFusionFamily

variable {Λ : Type u} [Fintype Λ] [DecidableEq Λ]
variable {α : Type v} [Fintype α] [DecidableEq α]
variable (Fus : CompleteZipperFusionFamily Λ α)

/-- The source-oriented full change of triple-fusion basis.  It maps the
left-associated fusion coordinates to the right-associated fusion coordinates.

Its orientation is opposite to `BNTFusionIsometryFamily.tripleFusionComparison`:
the rows are right-tree coordinates and the columns are left-tree coordinates.

Source: arXiv:1511.08090, equation `Fmove`, lines 248--251. -/
noncomputable def fullPrintedFMatrix (a b c : Λ) :
    Matrix (Fus.RightTripleIndex a b c) (Fus.LeftTripleIndex a b c) ℂ :=
  Fus.rightTripleAnalysisFull a b c * Fus.leftTripleSynthesisFull a b c

/-- The source-oriented full comparison intertwines the two direct sums of
final-block letters.

Source: arXiv:1511.08090, equations `zippercondition2`, `pentagon3`, and the
argument at lines 247--277. -/
theorem rightTripleDirectSumLetter_mul_fullPrintedFMatrix
    (a b c : Λ) (i l : α) :
    Fus.rightTripleDirectSumLetter a b c i l * Fus.fullPrintedFMatrix a b c =
      Fus.fullPrintedFMatrix a b c * Fus.leftTripleDirectSumLetter a b c i l := by
  rw [fullPrintedFMatrix, ← Matrix.mul_assoc, ← Fus.rightTripleAnalysisFull_mul_tripleProductLetter,
    Matrix.mul_assoc, Fus.tripleProductLetter_mul_leftTripleSynthesisFull, Matrix.mul_assoc]

/-- The full source-oriented comparison carries the right-associated synthesis
map to the left-associated synthesis map. -/
theorem rightTripleSynthesisFull_mul_fullPrintedFMatrix (a b c : Λ) :
    Fus.rightTripleSynthesisFull a b c * Fus.fullPrintedFMatrix a b c =
      Fus.leftTripleSynthesisFull a b c := by
  rw [fullPrintedFMatrix, ← Matrix.mul_assoc, ← Fus.leftTripleSupport_eq_rightTripleSupport,
    Matrix.mul_assoc, Fus.leftTripleAnalysisFull_mul_synthesis, Matrix.mul_one]

/-- The full comparison in the opposite orientation. -/
noncomputable def fullInversePrintedFMatrix (a b c : Λ) :
    Matrix (Fus.LeftTripleIndex a b c) (Fus.RightTripleIndex a b c) ℂ :=
  Fus.leftTripleAnalysisFull a b c * Fus.rightTripleSynthesisFull a b c

/-- The two full comparison matrices are inverse in this order. -/
theorem fullPrintedFMatrix_mul_fullInversePrintedFMatrix (a b c : Λ) :
    Fus.fullPrintedFMatrix a b c * Fus.fullInversePrintedFMatrix a b c = 1 := by
  rw [fullPrintedFMatrix, fullInversePrintedFMatrix, Matrix.mul_assoc,
    ← Matrix.mul_assoc (Fus.leftTripleSynthesisFull a b c),
    Fus.leftTripleSupport_eq_rightTripleSupport, Matrix.mul_assoc,
    Fus.rightTripleAnalysisFull_mul_synthesis, Matrix.mul_one,
    Fus.rightTripleAnalysisFull_mul_synthesis]

/-- The two full comparison matrices are inverse in the other order. -/
theorem fullInversePrintedFMatrix_mul_fullPrintedFMatrix (a b c : Λ) :
    Fus.fullInversePrintedFMatrix a b c * Fus.fullPrintedFMatrix a b c = 1 := by
  rw [fullInversePrintedFMatrix, Matrix.mul_assoc,
    Fus.rightTripleSynthesisFull_mul_fullPrintedFMatrix,
    Fus.leftTripleAnalysisFull_mul_synthesis]

/-- Include a fixed final label in the right-associated full coordinate space. -/
def rightFinalRow (a b c d : Λ) :
    Fus.RightTripleMultiplicity a b c d × Fin (Fus.bondDim d) →
      Fus.RightTripleIndex a b c :=
  fun x => ⟨d, x⟩

/-- Include a fixed final label in the left-associated full coordinate space. -/
def leftFinalRow (a b c d : Λ) :
    Fus.LeftTripleMultiplicity a b c d × Fin (Fus.bondDim d) →
      Fus.LeftTripleIndex a b c :=
  fun x => ⟨d, x⟩

private theorem rectangularIntertwiner_eq_zero (d e : Λ) (hde : d ≠ e)
    (C : Matrix (Fin (Fus.bondDim d)) (Fin (Fus.bondDim e)) ℂ)
    (hC : ∀ (i k : α), Fus.tensor d (i, k) * C = C * Fus.tensor e (i, k)) :
    C = 0 := by
  calc
    C = (∑ i : α, ∑ k : α, Fus.finalBlockSelector d (i, k) • Fus.tensor d (i, k)) * C := by
      rw [Fus.finalBlockSelector_sum d d, ite_eq_left rfl, Matrix.one_mul]
    _ = C * (∑ i : α, ∑ k : α, Fus.finalBlockSelector d (i, k) • Fus.tensor e (i, k)) := by
      simp only [Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, hC]
    _ = 0 := by rw [Fus.finalBlockSelector_sum d e, ite_eq_right hde, Matrix.mul_zero]

/-- An entry of a direct sum of final-block letters, repeated over arbitrary multiplicity
spaces, times a matrix. -/
theorem blockLetter_mul_apply {M : Λ → Type*} {κ : Type*} [∀ d, Fintype (M d)]
    [∀ d, DecidableEq (M d)] (i k : α)
    (N : Matrix ((d : Λ) × (M d × Fin (Fus.bondDim d))) κ ℂ) (d : Λ) (m : M d)
    (x : Fin (Fus.bondDim d)) (y : κ) :
    ((Matrix.blockDiagonal' fun d => (1 : Matrix (M d) (M d) ℂ) ⊗ₖ Fus.tensor d (i, k)) * N)
      ⟨d, m, x⟩ y = ∑ z, Fus.tensor d (i, k) x z * N ⟨d, m, z⟩ y := by
  simp [Matrix.mul_apply, Fintype.sum_sigma, Fintype.sum_prod_type,
    Matrix.blockDiagonal'_apply, Matrix.one_apply, dite_mul]

/-- An entry of a matrix times a direct sum of final-block letters, repeated over arbitrary
multiplicity spaces. -/
theorem mul_blockLetter_apply {M : Λ → Type*} {κ : Type*} [∀ d, Fintype (M d)]
    [∀ d, DecidableEq (M d)] (i k : α)
    (N : Matrix κ ((d : Λ) × (M d × Fin (Fus.bondDim d))) ℂ) (d : Λ) (m : M d)
    (x : κ) (y : Fin (Fus.bondDim d)) :
    (N * Matrix.blockDiagonal' fun d => (1 : Matrix (M d) (M d) ℂ) ⊗ₖ Fus.tensor d (i, k))
      x ⟨d, m, y⟩ = ∑ z, N x ⟨d, m, z⟩ * Fus.tensor d (i, k) z y := by
  simp [Matrix.mul_apply, Fintype.sum_sigma, Fintype.sum_prod_type,
    Matrix.blockDiagonal'_apply, Matrix.one_apply, mul_dite]

/-- The full comparison intertwines the final-block letters, read between one right-tree
multiplicity and one left-tree multiplicity. -/
private theorem tensor_mul_fullPrintedFMatrix_corner (a b c d e : Λ)
    (m : Fus.RightTripleMultiplicity a b c d) (n : Fus.LeftTripleMultiplicity a b c e) (i k : α) :
    Fus.tensor d (i, k) *
        (Matrix.of fun u v => Fus.fullPrintedFMatrix a b c ⟨d, m, u⟩ ⟨e, n, v⟩) =
      (Matrix.of fun u v => Fus.fullPrintedFMatrix a b c ⟨d, m, u⟩ ⟨e, n, v⟩) *
        Fus.tensor e (i, k) := by
  ext u v
  have h := congrFun₂ (Fus.rightTripleDirectSumLetter_mul_fullPrintedFMatrix a b c i k)
    ⟨d, m, u⟩ ⟨e, n, v⟩
  rw [rightTripleDirectSumLetter, leftTripleDirectSumLetter, blockLetter_mul_apply,
    mul_blockLetter_apply] at h
  exact h

/-- The bond-amplified corner of the printed comparison at a fixed final label. -/
noncomputable def printedFMatrixAmplified (a b c d : Λ) :
    Matrix (Fus.RightTripleMultiplicity a b c d × Fin (Fus.bondDim d))
      (Fus.LeftTripleMultiplicity a b c d × Fin (Fus.bondDim d)) ℂ :=
  (Fus.fullPrintedFMatrix a b c).submatrix
    (Fus.rightFinalRow a b c d) (Fus.leftFinalRow a b c d)

/-- The full printed comparison has no corner between distinct final labels.

The simultaneous inverse of the block letters extracts the identity in one
final block and zero in every other block.

Source: arXiv:1511.08090, the simultaneous inverse and fixed-final extraction
at lines 269--277. -/
theorem fullPrintedFMatrix_finalSector_eq_zero
    (a b c d d' : Λ) (hdd' : d ≠ d') :
    (Fus.fullPrintedFMatrix a b c).submatrix
      (Fus.rightFinalRow a b c d) (Fus.leftFinalRow a b c d') = 0 := by
  funext ⟨m, x⟩ ⟨n, y⟩
  exact congrFun₂ (Fus.rectangularIntertwiner_eq_zero d d' hdd' _
    (Fus.tensor_mul_fullPrintedFMatrix_corner a b c d d' m n)) x y

/-- The fixed-final corner of the printed comparison acts only on fusion
multiplicity coordinates.

Source: arXiv:1511.08090, the injectivity argument and tensor-factor
conclusion at lines 269--277. -/
theorem exists_printedFMatrixAmplified_eq_kronecker_one (a b c d : Λ) :
    ∃ F : Matrix (Fus.RightTripleMultiplicity a b c d)
        (Fus.LeftTripleMultiplicity a b c d) ℂ,
      Fus.printedFMatrixAmplified a b c d =
        F ⊗ₖ (1 : Matrix (Fin (Fus.bondDim d)) (Fin (Fus.bondDim d)) ℂ) := by
  apply Matrix.exists_eq_kronecker_one_of_intertwines_span_eq_top
    (Fus.tensor d) (Fus.printedFMatrixAmplified a b c d)
    (Fus.tensor_injective d).span_eq_top
  rintro ⟨i, k⟩
  funext ⟨m, x⟩ ⟨n, y⟩
  simpa [printedFMatrixAmplified, rightFinalRow, leftFinalRow, Matrix.submatrix_apply,
    Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply] using
    congrFun₂ (Fus.tensor_mul_fullPrintedFMatrix_corner a b c d d m n i k) x y

/-- The printed $F$-matrix.  Its rows are the right-tree indices
$(f,\lambda,\sigma)$ and its columns are the left-tree indices
$(e,\mu,\nu)$.  It is the multiplicity factor of
$R_d^+L_d$, where $R_d^+L_d$ acts as this matrix tensored with the identity on
the final bond space.

Source: arXiv:1511.08090, equation `Fmove`, lines 248--251, and the
fixed-final extraction at lines 269--277. -/
noncomputable def printedFMatrix (a b c d : Λ) :
    Matrix (Fus.RightTripleMultiplicity a b c d)
      (Fus.LeftTripleMultiplicity a b c d) ℂ :=
  Classical.choose (Fus.exists_printedFMatrixAmplified_eq_kronecker_one a b c d)

/-- The bond-amplified fixed-final comparison is the printed $F$-matrix
tensored with the identity. -/
theorem printedFMatrixAmplified_eq_kronecker_one (a b c d : Λ) :
    Fus.printedFMatrixAmplified a b c d =
      Fus.printedFMatrix a b c d ⊗ₖ
        (1 : Matrix (Fin (Fus.bondDim d)) (Fin (Fus.bondDim d)) ℂ) :=
  Classical.choose_spec (Fus.exists_printedFMatrixAmplified_eq_kronecker_one a b c d)

/-- **The printed F-move.**  The left-associated triple fusion tensors are
linear combinations of the right-associated triple fusion tensors:
\[
 (X^e_{ab,\mu}\otimes 1)X^d_{ec,\nu}
 =\sum_{f,\lambda,\sigma}
   (F^{abc}_d)^{f\lambda\sigma}_{e\mu\nu}
   (1\otimes X^f_{bc,\lambda})X^d_{af,\sigma}.
\]

The statement assumes only the complete zipper fusion family above.  It does
not use the length-independence, selector, or present-blocking hypotheses of
the restricted positive-diagonal specialization.

Source: arXiv:1511.08090, equation `Fmove`, lines 248--251, with the
fixed-final argument at lines 252--277. -/
theorem rightTripleSynthesis_mul_printedFMatrix (a b c d : Λ) :
    Fus.rightTripleSynthesis a b c d *
        (Fus.printedFMatrix a b c d ⊗ₖ
          (1 : Matrix (Fin (Fus.bondDim d)) (Fin (Fus.bondDim d)) ℂ)) =
      Fus.leftTripleSynthesis a b c d := by
  rw [← Fus.printedFMatrixAmplified_eq_kronecker_one a b c d]
  funext x y
  have hFull := Fus.rightTripleSynthesisFull_mul_fullPrintedFMatrix a b c
  have hEntry := congrArg
    (fun M => M x (Fus.leftFinalRow a b c d y)) hFull
  rw [Matrix.mul_apply, Fintype.sum_sigma] at hEntry
  rw [Finset.sum_eq_single d
    (fun e _ hed => Finset.sum_eq_zero fun q _ => by
      have hZero : Fus.fullPrintedFMatrix a b c ⟨e, q⟩
          (Fus.leftFinalRow a b c d y) = 0 := by
        simpa [Matrix.submatrix_apply, rightFinalRow, leftFinalRow] using
          congrArg (fun M => M q y)
            (Fus.fullPrintedFMatrix_finalSector_eq_zero a b c e d hed)
      rw [hZero, mul_zero])
    (fun h => absurd (Finset.mem_univ d) h)] at hEntry
  simpa [Matrix.mul_apply, printedFMatrixAmplified, Matrix.submatrix_apply,
    rightTripleSynthesisFull, leftTripleSynthesisFull, rightFinalRow,
    leftFinalRow] using hEntry

end CompleteZipperFusionFamily

end MPOTensor

end CompleteZipperFusion

section CompleteZipperFusionTrace

/-!
## Normalized trace of the constructed fusion comparison

The fixed-final comparison is scalar on the final virtual bond. Its
multiplicity entry can therefore be recovered by the normalized trace of
the actual right analysis followed by left synthesis. This gives a direct
coordinate bridge to the source-oriented action L matrix without choosing
a new basis or a new normalization.

Source: arXiv:1511.08090, `Fmove`, and Garre-Rubio--Lootens--Molnár,
arXiv:2203.12563v3, `1Fsymbol` and `eq:F_symbol2`.
-/

namespace MPOTensor.CompleteZipperFusionFamily

universe u v

variable {Λ : Type u} [Fintype Λ] [DecidableEq Λ]
  {α : Type v} [Fintype α] [DecidableEq α]
  (Fus : CompleteZipperFusionFamily Λ α)

/-- A fixed pair of multiplicity indices in the actual triple-tree
comparison leaves the printed coefficient times the identity final bond. -/
theorem rightTripleAnalysis_mul_leftTripleSynthesis_eq_smul_one
    (a b c d : Λ) (q : Fus.RightTripleMultiplicity a b c d)
    (t : Fus.LeftTripleMultiplicity a b c d) :
    (Fus.rightTripleAnalysis a b c d).submatrix (fun z ↦ (q, z)) id *
        (Fus.leftTripleSynthesis a b c d).submatrix id (fun z ↦ (t, z)) =
      Fus.printedFMatrix a b c d q t •
        (1 : Matrix (Fin (Fus.bondDim d)) (Fin (Fus.bondDim d)) ℂ) := by
  ext z w
  change _ = Fus.printedFMatrix a b c d q t *
    (1 : Matrix (Fin (Fus.bondDim d)) (Fin (Fus.bondDim d)) ℂ) z w
  have h := congrArg (fun C ↦ C (q, z) (t, w))
    (Fus.printedFMatrixAmplified_eq_kronecker_one a b c d)
  simpa only [printedFMatrixAmplified, fullPrintedFMatrix, Matrix.submatrix_apply,
    rightFinalRow, leftFinalRow, Matrix.mul_apply, rightTripleAnalysisFull,
    leftTripleSynthesisFull, Matrix.kroneckerMap_apply, id_eq] using h

/-- The normalized trace reads a printed multiplicity entry from the
actual right-analysis/left-synthesis contraction. The positive bond
dimension is a field of the complete zipper family. -/
theorem printedFMatrix_eq_inv_dim_mul_trace
    (a b c d : Λ) (q : Fus.RightTripleMultiplicity a b c d)
    (t : Fus.LeftTripleMultiplicity a b c d) :
    Fus.printedFMatrix a b c d q t = (Fus.bondDim d : ℂ)⁻¹ *
      Matrix.trace ((Fus.rightTripleAnalysis a b c d).submatrix (fun z ↦ (q, z)) id *
        (Fus.leftTripleSynthesis a b c d).submatrix id (fun z ↦ (t, z))) := by
  rw [Fus.rightTripleAnalysis_mul_leftTripleSynthesis_eq_smul_one,
    Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul,
    mul_comm (Fus.printedFMatrix a b c d q t), ← mul_assoc,
    inv_mul_cancel₀ (by exact_mod_cast (Fus.bondDim_pos d).ne'), one_mul]

end MPOTensor.CompleteZipperFusionFamily

end CompleteZipperFusionTrace
