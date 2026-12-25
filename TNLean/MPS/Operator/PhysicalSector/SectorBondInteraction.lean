/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Operator.PhysicalSector.CommutingBondEtaCyclicCore

/-!
# Neighboring interactions in sector coordinates

A two-site operator assembled from a matrix for each ordered pair of one-site sectors acts on the
right register of the first site and the left register of the second. All its periodic translates
commute.

Source: Beigi, J. Phys. A 45 (2012) 025306, Section III, equations (2)--(3); the same formula is
arXiv:1606.00608, Appendix C.2, equation `expression`, lines 1569--1594.
-/

@[expose] public section

open scoped Matrix Kronecker
open ManyBody

namespace MPSTensor

/-- Assemble a neighboring interaction from its sector matrices, with
identity on the two exterior registers. Source context: arXiv:1010.3732,
Sections II.D.2 and II.F.2; the sector-coordinate formula is the neighboring
operator decomposition of Beigi, J. Phys. A 45 (2012) 025306, Section III,
equations (2)–(3). -/
noncomputable def sectorBondInteraction {K d : ℕ} (dl dr : Fin K → ℕ)
    (e : Matrix.EtaSiteIndex K dl dr ≃ Fin d)
    (η : (q h : Fin K) →
      Matrix (Matrix.EtaEdgeIndex dl dr q h) (Matrix.EtaEdgeIndex dl dr q h) ℂ) :
    MPOTensor.ChainOperator d 2 :=
  Matrix.reindex (finTwoArrowEquiv (Fin d)).symm
    (finTwoArrowEquiv (Fin d)).symm
    (Matrix.reindex (Matrix.etaPairSpatialBlockEquiv e)
      (Matrix.etaPairSpatialBlockEquiv e)
      (Matrix.blockDiagonal' fun qh : Fin K × Fin K =>
        ((1 : Matrix (Fin (dl qh.1)) (Fin (dl qh.1)) ℂ) ⊗ₖ
          η qh.1 qh.2) ⊗ₖ
            (1 : Matrix (Fin (dr qh.2)) (Fin (dr qh.2)) ℂ)))

/-- In sector coordinates a sector bond is the direct sum of its edge matrices, with identities on
the exterior registers. -/
theorem reindex_sectorBondInteraction {K d : ℕ} (dl dr : Fin K → ℕ)
    (e : Matrix.EtaSiteIndex K dl dr ≃ Fin d)
    (η : (q h : Fin K) →
      Matrix (Matrix.EtaEdgeIndex dl dr q h) (Matrix.EtaEdgeIndex dl dr q h) ℂ) :
    Matrix.reindex (Matrix.etaPairSpatialBlockEquiv e).symm
        (Matrix.etaPairSpatialBlockEquiv e).symm
        (Matrix.reindex (Matrix.etaPairSpatialBlockEquiv e) (Matrix.etaPairSpatialBlockEquiv e)
          (Matrix.blockDiagonal' fun qh : Fin K × Fin K ↦
            ((1 : Matrix (Fin (dl qh.1)) (Fin (dl qh.1)) ℂ) ⊗ₖ η qh.1 qh.2) ⊗ₖ
              (1 : Matrix (Fin (dr qh.2)) (Fin (dr qh.2)) ℂ))) =
      Matrix.blockDiagonal' fun qh : Fin K × Fin K ↦
        ((1 : Matrix (Fin (dl qh.1)) (Fin (dl qh.1)) ℂ) ⊗ₖ η qh.1 qh.2) ⊗ₖ
          (1 : Matrix (Fin (dr qh.2)) (Fin (dr qh.2)) ℂ) :=
  (Matrix.reindex (Matrix.etaPairSpatialBlockEquiv e)
    (Matrix.etaPairSpatialBlockEquiv e)).symm_apply_apply _

/-- Every pair of periodic translates of a sector-decomposed bond
interaction commutes, including sectors carrying unused physical states.
Source context: arXiv:1010.3732, Section II.F.2; Beigi, J. Phys. A 45 (2012)
025306, Section III, equations (2)–(3). -/
theorem sectorBondInteraction_translate_commute {K d N : ℕ}
    (dl dr : Fin K → ℕ) (e : Matrix.EtaSiteIndex K dl dr ≃ Fin d)
    (η : (q h : Fin K) →
      Matrix (Matrix.EtaEdgeIndex dl dr q h) (Matrix.EtaEdgeIndex dl dr q h) ℂ)
    (hN : 2 ≤ N) (i j : Fin N) :
    Commute (placeAlong (X := fun _ ↦ Fin d) (ringWindow hN i) (sectorBondInteraction dl dr e η))
      (placeAlong (X := fun _ ↦ Fin d) (ringWindow hN j) (sectorBondInteraction dl dr e η)) := by
  exact MPOTensor.placeAlong_ringWindow_commute_of_etaPair_decomposition hN dl dr e η _
    (reindex_sectorBondInteraction dl dr e η) i j

end MPSTensor
