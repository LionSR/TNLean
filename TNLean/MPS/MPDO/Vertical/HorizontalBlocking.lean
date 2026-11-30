/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.CanonicalForm.BNTPresentation.SectorBlocking
import TNLean.MPS.CanonicalForm.SimpleMPO.HorizontalBNT
import TNLean.MPS.Operator.Product.BlockOp

/-!
# BNT-refined horizontal form under physical blocking

Positive-length physical blocking and bijective physical relabelling preserve
BNT-refined horizontal form. The sector representatives and copy weights are
blocked, the physical alphabet is relabeled by the canonical ket--bra
equivalence, and every copy retains its original virtual gauge.

This is the blocking fact used when Proposition 4.13 is applied both to an MPO
tensor and to its two-site blocked tensor in Appendix C.4 of
arXiv:1606.00608, lines 1951--1956.
-/

open scoped Matrix BigOperators

namespace MPOTensor

variable {α : Type*} [Fintype α] {D : ℕ}

/-- Bijective relabelling of the physical alphabet preserves BNT-refined horizontal form. -/
theorem IsHorizontalCF.reindexPhysical {α' : Type*} [Fintype α']
    {M : MPTensor (α × α) (Fin D)} (hHorizontal : IsHorizontalCF M) (e : α' ≃ α) :
    IsHorizontalCF (reindexPhysical e M) := by
  classical
  obtain ⟨S, hCF, hTotal, Xcopy, hX⟩ := hHorizontal
  subst D
  let S' := S.reindexPhysical (Equiv.prodCongr e e)
  have hCF' : MPSTensor.IsLeftCanonicalBNTPresentation S' :=
    MPSTensor.SectorDecomposition.IsLeftCanonicalBNTPresentation.reindexPhysical hCF
      (Equiv.prodCongr e e)
  refine ⟨S', hCF', rfl, ?_⟩
  simp only [S', MPSTensor.SectorDecomposition.reindexPhysical_totalCopies,
    MPSTensor.SectorDecomposition.reindexPhysical_toTensor, Kraus.reindexPhysical]
  exact ⟨Xcopy, fun i ↦ hX (e i.1, e i.2)⟩

/-- Positive-length physical blocking preserves BNT-refined horizontal form.

The proof blocks the BNT sector decomposition, transports it through the
canonical ket--bra physical-index equivalence, and uses the same block-diagonal
virtual gauge on every blocked word.

Source: arXiv:1606.00608, Appendix C.4, lines 1951--1956. -/
theorem IsHorizontalCF.blockOp {M : MPTensor (α × α) (Fin D)}
    (hHorizontal : IsHorizontalCF M) (L : ℕ) (hL : 0 < L) :
    IsHorizontalCF (M.blockOp L) := by
  classical
  obtain ⟨S, hCF, hTotal, Xcopy, hX⟩ := hHorizontal
  subst D
  let e : (Fin L → α) × (Fin L → α) ≃ (Fin L → α × α) :=
    (Equiv.arrowProdEquivProdArrow (Fin L) (fun _ ↦ α) (fun _ ↦ α)).symm
  let S' := (S.block L).reindexPhysical e
  have hCF' : MPSTensor.IsLeftCanonicalBNTPresentation S' :=
    MPSTensor.SectorDecomposition.IsLeftCanonicalBNTPresentation.reindexPhysical
      (MPSTensor.SectorDecomposition.IsLeftCanonicalBNTPresentation.block hCF hL) e
  refine ⟨S', hCF', rfl, ?_⟩
  simp only [S', MPSTensor.SectorDecomposition.reindexPhysical_totalCopies,
    MPSTensor.SectorDecomposition.block_totalCopies,
    MPSTensor.SectorDecomposition.reindexPhysical_toTensor,
    Kraus.reindexPhysical]
  rw [← MPSTensor.SectorDecomposition.block_toTensor]
  refine ⟨Xcopy, ?_⟩
  let X := MPSTensor.globalGaugeOfBlocks Xcopy
  intro i
  change Kraus.evalWord M (List.ofFn (e i)) =
    (X : Matrix (Fin S.totalDim) (Fin S.totalDim) ℂ) *
      Kraus.evalWord S.toTensor (List.ofFn (e i)) *
        (((X)⁻¹ : GL (Fin S.totalDim) ℂ) : Matrix (Fin S.totalDim) (Fin S.totalDim) ℂ)
  exact MPTensor.evalWord_gauge X (fun k ↦ (hX k).trans (cast_eq _ _)) (List.ofFn (e i))

end MPOTensor
