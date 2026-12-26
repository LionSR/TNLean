/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.ParentHamiltonian.Commuting.Defs
public import TNLean.MPS.RFP.VirtualBondProjector
import TNLean.MPS.ParentHamiltonian.BlockGroundSpace.BlockSumGroundSpace
import TNLean.MPS.ParentHamiltonian.Commuting.LocalSupportTransport
import TNLean.MPS.RFP.ResidualWordSpan

/-!
# Commuting parent interactions for a direct sum of distinct sectors

The residual tensors of a renormalization fixed point with several distinct normal sectors form
one isometry on the pairs of virtual indices within a sector. The two-site ground space of the
direct sum is the sum of the sector ground spaces, so its nearest-neighbor parent interactions
commute by `hasOverlappingTwoSiteCommutation_of_groundSpace_eq_iSup`.

**Scope restriction (multiplicity-one distinct sectors):** the theorems treat the direct sum of
the basis tensors, with one copy of each distinct sector. The parent interaction of a tensor with
repeated copies and arbitrary weights is the same; see
`docs/paper-gaps/cpsv16_nncph_ground_state_scope.tex`.

Source: arXiv:1606.00608, equations `III_CFI_RFP` and `eq:III_isometry`, lines 543--555,
equations (3.16)--(3.18), lines 549--578, and Appendix B, lines 1305--1307.
-/

@[expose] public section

open scoped Matrix BigOperators

namespace MPSTensor.IsLeftCanonicalBNTPresentation

variable {d : ℕ} {P : SectorDecomposition (Fin d)}

/-- The sectors of a direct sum that is a renormalization fixed point have structural forms whose
residual tensors together form one isometry.

Source: arXiv:1606.00608, equations `III_CFI_RFP` and `eq:III_isometry`, lines 543--555. -/
theorem exists_appendixBStructuralData_isResidualIsometryFamily
    (hCF : IsLeftCanonicalBNTPresentation P)
    (hRFP : IsTransferIdempotent (directSumTensor P.basis)) :
    ∃ h : (j : Fin P.basisCount) → AppendixBStructuralData (P.basis j),
      IsResidualIsometryFamily fun j ↦ (h j).U := by
  obtain ⟨X, Λ, U, hX, hΛ, _hTrace, hBasis, hU⟩ :=
    hCF.exists_residualIsometryFamily_of_isTransferIdempotent_basisDirectSum hRFP
  exact ⟨fun j ↦
    { X := X j
      Λ := fun k ↦ Real.sqrt (Λ j k)
      U := U j
      hX_det := hX j
      hΛ_pos := fun k ↦ Real.sqrt_pos.2 (hΛ j k)
      hU_pair := fun p q ↦ by
        simpa [Prod.ext_iff] using hU.sum_star_mul_eq ⟨j, p⟩ ⟨j, q⟩
      hA_eq := hBasis j }, hU⟩

/-- The direct sum of the distinct sectors of a renormalization fixed point has commuting
nearest-neighbor parent interactions on every periodic chain of length greater than two.

Source: arXiv:1606.00608, Definition 3.9, lines 517--524, Theorem 3.10, lines 534--541, and
Appendix B, lines 1305--1307. -/
theorem rfp_implies_nncph_basisDirectSum
    (hCF : IsLeftCanonicalBNTPresentation P)
    (hRFP : IsTransferIdempotent (directSumTensor P.basis))
    (N : ℕ) (hN : 2 < N) :
    IsNNCPH (directSumTensor P.basis) N := by
  obtain ⟨h, hU⟩ := hCF.exists_appendixBStructuralData_isResidualIsometryFamily hRFP
  have hground : groundSpace (directSumTensor P.basis) 2 = ⨆ j, groundSpace (P.basis j) 2 := by
    rw [← toTensorFromBlocks_one_eq_directSumTensor P.basis]
    exact groundSpace_toTensorFromBlocks_eq_iSup (fun _ ↦ 1) P.basis (by simp) 2
  exact isNNCPH_of_hasOverlappingTwoSiteCommutation
    (hasOverlappingTwoSiteCommutation_of_groundSpace_eq_iSup h
      hU.residualFamilyPhysicalIsometryMatrix_isometry hground) hN

end MPSTensor.IsLeftCanonicalBNTPresentation
