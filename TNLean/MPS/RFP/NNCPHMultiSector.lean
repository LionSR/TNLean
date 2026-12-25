/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.CanonicalForm.BNTPresentation.LeftCanonical
public import TNLean.MPS.CanonicalForm.RenormalizationFixedPoint.BNTOrthogonality
public import TNLean.MPS.ParentHamiltonian.Commuting.Defs
import TNLean.MPS.ParentHamiltonian.BlockGroundSpace.BlockGroundSpaceAtInjectivityLength
import TNLean.MPS.RFP.ResidualWordSpan
import TNLean.MPS.RFP.ResidualFamilyCommutation

/-!
# Nearest-neighbor ground spaces for multiplicity-one RFP sectors

This file applies the general simultaneous one-site span theorem to a
multiplicity-one family of distinct normal sectors whose direct sum is a
renormalization fixed point.

## Nearest-neighbor commuting parent ground spaces for distinct RFP sectors

This file proves the forward nearest-neighbor commuting parent-Hamiltonian
ground-space condition for the multiplicity-one direct sum of the distinct
basis sectors of a BNT canonical form.

**Scope restriction (multiplicity-one distinct sectors):** the ground-space theorems treat
the direct sum of the BNT basis tensors, with one copy of each distinct sector.
`IsBNTSectorPresentation.tfae_isTransferIdempotent_zcl_nncph` extends them to arbitrary
weights and multiplicities; see `docs/paper-gaps/cpsv16_nncph_ground_state_scope.tex`.

### References

* Cirac--Perez-Garcia--Schuch--Verstraete, arXiv:1606.00608, Definition 3.9
  and Theorem 3.10, lines 517--541.
* Perez-Garcia--Verstraete--Wolf--Cirac, arXiv:quant-ph/0608197, Theorem 12,
  proof lines 1430--1456.
-/

@[expose] public section

section

namespace MPSTensor.IsLeftCanonicalBNTPresentation

variable {d : ℕ} {P : SectorDecomposition (Fin d)}

/-- A multiplicity-one BNT family whose direct sum is a renormalization fixed
point has its nearest-neighbor parent-Hamiltonian ground space spanned by the
periodic matrix product vectors of its distinct basis sectors.

Source: arXiv:1606.00608, Definition 3.9, lines 517--524, and Theorem 3.10,
lines 534--541. -/
theorem rfp_hasParentHamiltonianGroundSpaceSpanning_basisDirectSum
    (hCF : IsLeftCanonicalBNTPresentation P)
    (hRFP : IsTransferIdempotent (directSumTensor P.basis)) :
    HasParentHamiltonianGroundSpaceSpanning
      (directSumTensor P.basis) 2 P.basis := by
  by_cases hd : d = 0
  · subst d
    intro N hN
    ext ψ
    have hψ : ψ = 0 := by
      funext σ
      exact Fin.elim0 (σ ⟨0, by omega⟩)
    subst ψ
    simp
  · let : NeZero d := ⟨hd⟩
    let : ∀ j : Fin P.basisCount, NeZero (P.basisDim j) :=
      fun j ↦ ⟨(hCF.basis_dim_pos j).ne'⟩
    have hnormal : ∀ j : Fin P.basisCount, Kraus.IsNormal (P.basis j) :=
      hCF.basis_isNormal
    have hOne : WordTupleSpanTop P.basis 1 :=
      wordTupleSpanTop_one_of_isTransferIdempotent_directSum P.basis
        hnormal hCF.basis_irreducible hCF.basis_left_canonical
          hCF.basis_distinct hRFP
    rw [← toTensorFromBlocks_one_eq_directSumTensor P.basis]
    exact
      hasParentHamiltonianGroundSpaceSpanning_toTensorFromBlocks_of_wordTupleSpanTop
        (fun _ ↦ 1) P.basis (by simp) one_pos hOne le_rfl

end MPSTensor.IsLeftCanonicalBNTPresentation

end

section

namespace MPSTensor

namespace IsLeftCanonicalBNTPresentation

variable {d : ℕ} {P : SectorDecomposition (Fin d)}

/-- The multiplicity-one direct sum of the distinct sectors of an RFP BNT
canonical form satisfies the all-chain nearest-neighbor commuting
parent-Hamiltonian ground-space condition.

Source: arXiv:1606.00608, Definition 3.9 and Theorem 3.10, lines 517--541.
The ground-space spanning argument follows arXiv:quant-ph/0608197, Theorem 12,
proof lines 1430--1456. -/
theorem rfp_implies_hasNNCPHGroundSpaces_basisDirectSum
    (hCF : IsLeftCanonicalBNTPresentation P)
    (hRFP : IsTransferIdempotent (directSumTensor P.basis)) :
    HasNNCPHGroundSpaces (directSumTensor P.basis) P.basis := by
  rw [hasNNCPHGroundSpaces_iff_forall_isNNCPH_and_groundSpaceSpanning]
  exact
    ⟨fun N hN ↦ hCF.rfp_implies_nncph_basisDirectSum hRFP N hN,
      hCF.rfp_hasParentHamiltonianGroundSpaceSpanning_basisDirectSum hRFP⟩

end IsLeftCanonicalBNTPresentation

end MPSTensor

end
