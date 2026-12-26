/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Operator.PhysicalSector.CommutingOverlappingCoordinates
import TNLean.MPS.MPDO.BNTSectors.GSNNCHSectorFamily
import TNLean.MPS.Operator.PhysicalSector.CommutingBondEtaDecomposition
import TNLean.MPS.Operator.PhysicalSector.CommutingBondEtaCyclicCore
import QICLean.Algebra.Kronecker.PiKroneckerProducts

/-!
# A three-site criterion for a commuting bond

The local overlapping commutator suffices at every ring length. The
sector decomposition of the pair operator is made after one sitewise
unitary. The cyclic product coordinates then give commutativity even
for the two opposite orientations of a ring of length two.

See Beigi, J. Phys. A 45 (2012) 025306, Lemma 2.1, and
`docs/new-results/exact-mpdo-rfp-markov-gibbs.tex`, Step 3.
-/

@[expose] public section

open scoped Matrix Kronecker ComplexOrder

namespace MPOTensor.CommutingBond

/-- A positive two-site operator commuting with its overlapping translate
is the pair matrix of a commuting bond on the original physical space. -/
theorem exists_of_overlappingLifts_commute {d : ℕ}
    (A : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (ha : A.PosSemidef)
    (hc : Commute (Matrix.leftOverlappingLift A) (Matrix.rightOverlappingLift A)) :
    ∃ B : CommutingBond d, B.pairBond = A := by
  obtain ⟨K, dl, dr, e, U, η, hu, _, _, _, hb⟩ :=
    Matrix.exists_positive_etaPair_decomposition_of_overlappingLifts_commute A ha hc.eq
  let f := finTwoArrowEquiv (Fin d)
  let Y := Matrix.reindex f.symm f.symm A
  have hy : pairBondMatrix Y = A := by
    ext x y
    simp [pairBondMatrix, Y, f, Matrix.reindex_apply, Matrix.submatrix_apply]
  have hp : Y.PosSemidef := ha.submatrix f
  let W := Matrix.piKronecker fun _ : Fin 2 ↦ Uᴴ
  let B : CommutingBond d :=
    { bond := singleKrausMap W Y
      bond_pos := (singleKrausMap_isCPMap W).map_posSemidef hp
      bond_comm := by
        intro N hn i j
        rw [singleKrausMap_sitewise_conjTranspose_two_eq, hy]
        exact placeAlong_ringWindow_commute_of_etaPair_decomposition hn dl dr e η
          (star (U ⊗ₖ U) * A * (U ⊗ₖ U)) hb i j }
  have hu₁ : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hu
  have hu₂ : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hu
  refine ⟨B.conj U hu₁ hu₂, ?_⟩
  have he : (B.conj U hu₁ hu₂).bond = Y := by
    let V := Matrix.piKronecker fun _ : Fin 2 ↦ U
    have hw : V * W = 1 := by
      unfold V W
      rw [← Matrix.conjTranspose_piKronecker, Matrix.piKronecker_const_mul_conjTranspose,
        hu₂, Matrix.piKronecker_one]
    change singleKrausMap V (singleKrausMap W Y) = Y
    rw [singleKrausMap_apply, singleKrausMap_apply, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, hw, Matrix.one_mul, Matrix.mul_assoc, ← Matrix.conjTranspose_mul,
      hw, Matrix.conjTranspose_one, Matrix.mul_one]
  rw [pairBond, he, hy]

end MPOTensor.CommutingBond
