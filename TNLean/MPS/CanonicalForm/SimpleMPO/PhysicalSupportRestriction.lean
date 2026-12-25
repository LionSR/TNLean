/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.CanonicalForm.SimpleMPO.BNTMarkovSectorProjectors
public import TNLean.MPS.CanonicalForm.SimpleMPO.CommonWeightAbsorption
public import TNLean.MPS.Operator.PhysicalSector.PhysicalSectorCoordinateTransport
public import QICLean.Algebra.Hermitian.OrthogonalProjection
import TNLean.MPS.CanonicalForm.SimpleMPO.BNTProjectorSelection

/-!
# BNT representatives on their physical sectors

A tensor whose physical slices are absorbed on both sides by an orthogonal one-site projection is
invariant under compression by it.  After the common copy weights are absorbed, every BNT
representative is injective and its slices are absorbed by its physical-sector projector.

## References

* [Cirac--Perez-Garcia--Schuch--Verstraete 2017] arXiv:1606.00608,
  Appendix C.2, equations `PjKiPj` and `generateMPDO`, lines 1733--1770
-/

@[expose] public section

open scoped Matrix BigOperators

namespace MPOTensor

variable {d e D : ℕ}

open PhysicalSectorFactorization

/-- Two-sided absorption of every physical slice by an orthogonal projection
implies invariance under compression by that projection.

Source: arXiv:1606.00608, Appendix C.2, equation `PjKiPj`, lines 1680--1691. -/
theorem changePhysicalBasis_eq_self_of_twoSided_physicalSlice
    (P : Matrix (Fin d) (Fin d) ℂ) (K : MPOTensor d D)
    (hP : IsOrthogonalProjection P)
    (hSupport : ∀ β α, P * physicalSlice K β α = physicalSlice K β α ∧
      physicalSlice K β α * P = physicalSlice K β α) :
    changePhysicalBasis P K = K := by
  ext ⟨i, j⟩ β α
  change (P * physicalSlice K β α * Pᴴ) i j = physicalSlice K β α i j
  rw [hP.1.eq, (hSupport β α).1, (hSupport β α).2]

/-- The common-weight-absorbed BNT representative is injective after the
source's common blocking.

Source: arXiv:1606.00608, Appendix C.2, equation `CFK`, lines 1660--1665. -/
theorem commonWeightAbsorbedBasis_isInjective
    (S : MPSTensor.SectorDecomposition (Fin d × Fin d))
    (hWeight : ∀ (j : Fin S.basisCount) (q q' : Fin (S.copies j)),
      S.weight j q = S.weight j q')
    (hSpan : MPSTensor.WordTupleSpanTop S.basis 1)
    (s : Fin S.basisCount) :
    Kraus.IsInjective (S.commonWeightAbsorbedBasis hWeight s) := by
  exact (hSpan.isInjective_one s).smul (S.commonWeight_ne_zero hWeight s)

/-- Every physical slice of a common-weight-absorbed BNT representative is absorbed on both sides by
the matching physical-sector projector.

**Scope restriction (closing matrices):** the generic statement retains the
nonzero-closing hypothesis used to construct the sector projectors.  The
source specialization derives this hypothesis in
`BNTThreeSiteReducedClosure.lean`.  This intermediate restriction is recorded
in `docs/paper-gaps/cpsv16_gsnnch_sector_decomposition.tex`.

Source: arXiv:1606.00608, Appendix C.2, equations `PjKiPj` and `CFK`, lines 1660--1665 and
1680--1691. -/
theorem bntSectorProjection_twoSided_physicalSlice_commonWeightAbsorbedBasis
    (S : MPSTensor.SectorDecomposition (Fin d × Fin d))
    (hWeight : ∀ (j : Fin S.basisCount) (q q' : Fin (S.copies j)),
      S.weight j q = S.weight j q')
    {R : (s : Fin S.basisCount) →
      Matrix (Fin (S.basisDim s)) (Fin (S.basisDim s)) ℂ}
    {ρ : Matrix (Fin d × Fin d × Fin d) (Fin d × Fin d × Fin d) ℂ}
    {C : Matrix (MPSTensor.BlockEntryIndex S.basisDim) (Fin d × Fin d) ℂ}
    (hC : MPSTensor.IsMPOBlockLeftInverse
      (fun j ↦ S.basis j) C)
    (hρ : IsThreeSiteFamilyClosure (fun j ↦ S.basis j) R ρ)
    (hη : EtaStructure ρ) (hR : ∀ s : Fin S.basisCount, R s ≠ 0)
    (s : Fin S.basisCount) (β α : Fin (S.basisDim s)) :
    bntSectorProjection hC hρ hη hR s *
          physicalSlice (S.commonWeightAbsorbedBasis hWeight s) β α =
        physicalSlice (S.commonWeightAbsorbedBasis hWeight s) β α ∧
      physicalSlice (S.commonWeightAbsorbedBasis hWeight s) β α *
          bntSectorProjection hC hρ hη hR s =
        physicalSlice (S.commonWeightAbsorbedBasis hWeight s) β α := by
  have hP := bntSectorProjection_isOrthogonal hC hρ hη hR s
  have hK : changePhysicalBasis (bntSectorProjection hC hρ hη hR s)
      (S.commonWeightAbsorbedBasis hWeight s) = S.commonWeightAbsorbedBasis hWeight s := by
    change changePhysicalBasis _ (S.commonWeight hWeight s • S.basis s) =
      S.commonWeight hWeight s • S.basis s
    rw [changePhysicalBasis_smul]
    exact congrArg _ (by simpa using changePhysicalBasis_bntSectorProjection_basis hC hρ hη hR s s)
  have h : bntSectorProjection hC hρ hη hR s *
        physicalSlice (S.commonWeightAbsorbedBasis hWeight s) β α *
          bntSectorProjection hC hρ hη hR s =
      physicalSlice (S.commonWeightAbsorbedBasis hWeight s) β α := by
    conv_lhs => rw [← hP.1.eq, hP.1.eq]
    nth_rewrite 2 [← hP.1.eq]
    exact congrArg (fun L : MPOTensor d (S.basisDim s) ↦ physicalSlice L β α) hK
  constructor
  · conv_lhs => rw [← h, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hP.2]
    exact h
  · conv_lhs => rw [← h, Matrix.mul_assoc, hP.2]
    exact h

end MPOTensor
