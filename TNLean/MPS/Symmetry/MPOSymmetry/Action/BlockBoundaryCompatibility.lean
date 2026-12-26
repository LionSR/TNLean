/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Operator.Boundary.BoundaryClosedness
public import TNLean.MPS.Operator.Boundary.BoundaryRepresentation

/-!
# Boundary compatibility of a direct sum of blocks

If an operator tensor acts exactly on every block of a tensor, it maps the states of the direct sum
with an arbitrary boundary to states of the same form, with a boundary independent of the length.

Source: Garre-Rubio, Lootens and Molnár, arXiv:2203.12563v3, Appendix A (`eq:compatible`) and
Section 5, lines 1729–1771.
-/

@[expose] public section

open MPTensor

open scoped Matrix BigOperators

namespace MPSTensor.MPOSymmetry

variable {d s χ : ℕ} {D : Fin s → ℕ} {M : Fin s → Fin s → ℕ}

/-- Per-block biorthogonal action decompositions lift to `IsBoundaryCompatible` for
the unweighted direct sum `toTensorFromBlocks (fun _ ↦ 1) B`, with a length-independent
block-diagonal output boundary. Source: GLM23, Appendix A (`eq:compatible`) and
Section 5, lines 1729–1771. -/
theorem isBoundaryCompatible_toTensorFromBlocks_of_biorthogonalDecomposition
    (T : MPOTensor d χ) (B : ∀ x : Fin s, MPSTensor d (D x))
    (V : ∀ x y, Fin (M x y) → Matrix (Fin (D y)) (Fin (χ * D x)) ℂ)
    (W : ∀ x y, Fin (M x y) → Matrix (Fin (χ * D x)) (Fin (D y)) ℂ)
    (hA : ∀ x : Fin s,
      IsBiorthogonalDecomposition (MPOTensor.actTensor T (B x))
        (fun q : (y : Fin s) × Fin (M x y) ↦ B q.1)
        (fun q ↦ V x q.1 q.2) (fun q ↦ W x q.1 q.2)) :
    MPOTensor.IsBoundaryCompatible T (toTensorFromBlocks (μ := fun _ ↦ 1) B) := by
  intro X Y
  let Zb : ∀ y : Fin s, Matrix (Fin (D y)) (Fin (D y)) ℂ := fun y ↦
    ∑ x : Fin s, ∑ μ : Fin (M x y),
      V x y μ * MPOTensor.productBoundary X (Matrix.finSigmaDiagonalBlocks Y x) * W x y μ
  refine ⟨(Matrix.reindex finSigmaFinEquiv finSigmaFinEquiv) (Matrix.blockDiagonal' Zb),
    fun L hL ↦ ?_⟩
  have hdiag (y : Fin s) :
      Matrix.finSigmaDiagonalBlocks
        ((Matrix.reindex finSigmaFinEquiv finSigmaFinEquiv) (Matrix.blockDiagonal' Zb)) y =
        Zb y := by
    ext a b
    simp [Matrix.finSigmaDiagonalBlocks, Matrix.finSigmaDiagonalBlock]
  have hsplit : (mpvWithBoundary (toTensorFromBlocks (μ := fun _ ↦ 1) B) Y :
      (Fin L → Fin d) → ℂ) =
      ∑ x : Fin s, (mpvWithBoundary (B x) (Matrix.finSigmaDiagonalBlocks Y x) :
        (Fin L → Fin d) → ℂ) := by
    funext w
    rw [mpvWithBoundary_toTensorFromBlocks_one, Finset.sum_apply]
  rw [hsplit, Matrix.mulVec_sum]
  have hterm (x : Fin s) :
      MPOTensor.mpoWithBoundary T X L *ᵥ
          (mpvWithBoundary (B x) (Matrix.finSigmaDiagonalBlocks Y x) : (Fin L → Fin d) → ℂ) =
        ∑ y : Fin s, ∑ μ : Fin (M x y),
          (mpvWithBoundary (B y)
            (V x y μ * MPOTensor.productBoundary X (Matrix.finSigmaDiagonalBlocks Y x) * W x y μ) :
            (Fin L → Fin d) → ℂ) := by
    rw [MPOTensor.mpoWithBoundary_mulVec_eq_sum_of_biorthogonalDecomposition
      T (B x) (fun q : (y : Fin s) × Fin (M x y) ↦ B q.1)
      (fun q ↦ V x q.1 q.2) (fun q ↦ W x q.1 q.2) (hA x) X _ hL, Fintype.sum_sigma]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  funext w
  rw [mpvWithBoundary_toTensorFromBlocks_one]
  simp only [Finset.sum_apply, hdiag]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hlin : (mpvWithBoundary (B y) (Zb y) : (Fin L → Fin d) → ℂ) =
      ∑ x : Fin s, ∑ μ : Fin (M x y),
        (mpvWithBoundary (B y)
          (V x y μ * MPOTensor.productBoundary X (Matrix.finSigmaDiagonalBlocks Y x) * W x y μ) :
          (Fin L → Fin d) → ℂ) := by
    simp only [Zb, mpvWithBoundary_eq_groundSpaceMap, map_sum]
  rw [hlin]
  simp only [Finset.sum_apply]

end MPSTensor.MPOSymmetry
