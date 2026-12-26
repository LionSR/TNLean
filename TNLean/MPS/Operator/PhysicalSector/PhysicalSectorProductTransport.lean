/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Operator.PhysicalSector.PhysicalSectorBondTwoSite
import TNLean.MPS.Operator.PhysicalSector.PhysicalSectorProductRealization
import TNLean.MPS.Operator.PhysicalSector.SitewisePhysicalMatrix
import QICLean.Algebra.Kronecker.PiKroneckerProducts
import QICLean.Channel.KrausMap.SingleKrausPositivity
import QICLean.Channel.KrausMap.SingleKrausMap

/-!
# Physical transport of the sector product realization

This file transports the cyclic neighboring-operator product from physical-sector
coordinates to the original physical coordinates.

## References

* [Cirac--Perez-Garcia--Schuch--Verstraete 2017] arXiv:1606.00608,
  Appendix C.2, Proposition C.8, lines 1581--1593

## Commuting form from a positive physical-sector factorization

A physical-sector factorization with positive neighboring contractions
determines the commuting bond of Proposition C.8. The exact finite-chain
product identity realizes every periodic MPO with scalar one, and hence gives
the commuting form `MPOTensor.CommutingForm`.

### Main declaration

* `PhysicalSectorFactorization.commutingForm`

### References

* [Cirac--Perez-Garcia--Schuch--Verstraete 2017] arXiv:1606.00608,
  Appendix C.2, Proposition C.8, lines 1571--1593

**Scope restriction (given physical-sector factorization):** Applies to
`mpo_eq_product_physicalBond_of_three_le`, `mpo_eq_product_physicalBond`,
`exists_positive_scalar_mpo_eq_product_physicalBond`, and `commutingForm`. Proposition `3to4`
assumes SAL (arXiv:1606.00608, Appendix C.2, Proposition C.8, lines 1571--1593), with
positivity of the neighboring operators obtained in the preceding Lemma `propSN`, lines
1441--1450. Here the first three declarations take `PhysicalSectorFactorization K` as a
hypothesis (recording only the conditional product or scalar identity, without a positivity
hypothesis), while `commutingForm` takes both `PhysicalSectorFactorization K` and positivity of
the neighboring operators as hypotheses. The source-faithful implication is
`MPOTensor.exists_commutingForm_mpo_eq_product_of_isSAL`; see
`docs/paper-gaps/cpgsv17_mpdo_sal_zcl_eta_local_structure.tex`.
-/

@[expose] public section

section

open scoped Matrix BigOperators Kronecker

open ManyBody

namespace MPOTensor.PhysicalSectorFactorization

variable {d D : ℕ} {K : MPOTensor d D}

/-- The sitewise product of the one-site physical coordinate matrix on a
chain of length `N`.

Source: arXiv:1606.00608, Appendix C.2, lines 1581--1583. -/
private noncomputable abbrev physicalCoordinateMatrixN
    (F : PhysicalSectorFactorization K) (N : ℕ) :
    Matrix (Fin N → Fin (Fintype.card (SectorSiteIndex F)))
      (Fin N → Fin d) ℂ :=
  (Matrix.piKronecker fun _ : Fin N ↦ F.physicalCoordinateMatrix)

/-- The sitewise physical coordinate matrix is an isometry. -/
private theorem physicalCoordinateMatrixN_isometry
    (F : PhysicalSectorFactorization K) (N : ℕ) :
    (F.physicalCoordinateMatrixN N)ᴴ * F.physicalCoordinateMatrixN N = 1 :=
  Matrix.piKronecker_const_isometry _ F.physicalCoordinateMatrix_isometry N

/-- The sitewise physical coordinate matrix is a coisometry. -/
private theorem physicalCoordinateMatrixN_coisometry
    (F : PhysicalSectorFactorization K) (N : ℕ) :
    F.physicalCoordinateMatrixN N * (F.physicalCoordinateMatrixN N)ᴴ = 1 := by
  rw [physicalCoordinateMatrixN, Matrix.piKronecker_const_mul_conjTranspose,
    F.physicalCoordinateMatrix_coisometry, Matrix.piKronecker_one]

/-- The length-`N` MPO transforms by the sitewise physical coordinate
matrix.

Source: arXiv:1606.00608, Appendix C.2, lines 1581--1583. -/
private theorem physicalCoordinateMatrixN_mpo
    (F : PhysicalSectorFactorization K) (N : ℕ) :
    singleKrausMap (F.physicalCoordinateMatrixN N) (mpo K N) =
      mpo F.sectorCoordinateTensor N := by
  rw [F.sectorCoordinateTensor_eq_changePhysicalBasis]
  exact singleKrausMap_piKronecker_mpo _ _ _

private theorem physicalCoordinateMatrixN_two
    (F : PhysicalSectorFactorization K) :
    F.physicalCoordinateMatrixN 2 =
      Matrix.reindex
        (finTwoArrowEquiv
          (Fin (Fintype.card (SectorSiteIndex F)))).symm
        (finTwoArrowEquiv (Fin d)).symm F.physicalCoordinateMatrixTwo := by
  ext s t
  simp [physicalCoordinateMatrixN, Matrix.piKronecker_apply,
    physicalCoordinateMatrixTwo, Matrix.reindex_apply,
    Matrix.kroneckerMap_apply, finTwoArrowEquiv]

private theorem singleKrausMap_physicalCoordinateMatrixN_two_physicalBond
    (F : PhysicalSectorFactorization K) :
    singleKrausMap (F.physicalCoordinateMatrixN 2) F.physicalBond =
      F.sectorBond := by
  have hV := F.physicalCoordinateMatrixTwo_coisometry
  rw [F.physicalCoordinateMatrixN_two, physicalBond, ← Matrix.reindex_singleKrausMap, sectorBond]
  congr 1
  simp only [physicalPairBond, singleKrausMap_apply, Matrix.conjTranspose_conjTranspose]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hV, Matrix.one_mul, Matrix.mul_assoc, hV,
    Matrix.mul_one]

/-- A translated physical bond is carried to the corresponding
sector-coordinate bond by the sitewise physical coordinate matrix.

Source: arXiv:1606.00608, Appendix C.2, Proposition C.8, lines
1581--1593. -/
private theorem physicalCoordinateMatrixN_placeAlong_ringWindow_physicalBond
    (F : PhysicalSectorFactorization K) {N : ℕ} (hN : 2 ≤ N) (i : Fin N) :
    singleKrausMap (F.physicalCoordinateMatrixN N)
        (placeAlong (X := fun _ ↦ Fin d) (ringWindow hN i) F.physicalBond) =
      placeAlong (X := fun _ ↦ Fin (Fintype.card (SectorSiteIndex F))) (ringWindow hN i)
        F.sectorBond := by
  have hone : singleKrausMap (F.physicalCoordinateMatrixN (N - 2)) 1 = 1 := by
    rw [singleKrausMap_apply, Matrix.mul_one, F.physicalCoordinateMatrixN_coisometry]
  apply (Matrix.reindex (windowComplementEquiv 2 N hN i)
    (windowComplementEquiv 2 N hN i)).injective
  rw [Matrix.reindex_singleKrausMap (windowComplementEquiv 2 N hN i),
    reindex_piKronecker_windowComplement, reindex_placeAlong_ringWindow_windowComplement,
    reindex_placeAlong_ringWindow_windowComplement, Matrix.singleKrausMap_kronecker,
    F.singleKrausMap_physicalCoordinateMatrixN_two_physicalBond, hone]

private theorem singleKrausMap_list_prod
    {a b : Type*} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (V : Matrix a b ℂ)
    (hiso : Vᴴ * V = 1) (hcoiso : V * Vᴴ = 1)
    (l : List (Matrix b b ℂ)) :
    singleKrausMap V l.prod = (l.map (singleKrausMap V)).prod := by
  induction l with
  | nil => simpa using hcoiso
  | cons A l ih =>
      rw [List.prod_cons, List.map_cons, List.prod_cons, ← ih,
        Matrix.singleKrausMap_mul_of_isometry V hiso]

private theorem physicalCoordinateMatrixN_product_physicalBond
    (F : PhysicalSectorFactorization K) {N : ℕ} (hN : 2 ≤ N) :
    singleKrausMap (F.physicalCoordinateMatrixN N)
        (List.ofFn fun i : Fin N ↦
          placeAlong (X := fun _ ↦ Fin d) (ringWindow hN i) F.physicalBond).prod =
      (List.ofFn fun i : Fin N ↦
        placeAlong (X := fun _ ↦ Fin (Fintype.card (SectorSiteIndex F))) (ringWindow hN i)
          F.sectorBond).prod := by
  rw [singleKrausMap_list_prod _ (F.physicalCoordinateMatrixN_isometry N)
    (F.physicalCoordinateMatrixN_coisometry N)]
  congr 1
  rw [List.map_ofFn]
  apply congrArg List.ofFn
  funext i
  exact F.physicalCoordinateMatrixN_placeAlong_ringWindow_physicalBond hN i

/-- For every length at least three, the MPO in the original physical
coordinates is the ordered product of the translated physical-sector bonds.

Source: arXiv:1606.00608, Appendix C.2, Proposition C.8, lines
1581--1593.
-/
private theorem mpo_eq_product_physicalBond_of_three_le
    (F : PhysicalSectorFactorization K) {N : ℕ} (hN : 3 ≤ N) :
    mpo K N =
      (List.ofFn fun i : Fin N ↦
        placeAlong (X := fun _ ↦ Fin d) (ringWindow (by omega : 2 ≤ N) i)
          F.physicalBond).prod := by
  have : NeZero N := ⟨by omega⟩
  have hiso := F.physicalCoordinateMatrixN_isometry N
  have hinj : Function.Injective (singleKrausMap (F.physicalCoordinateMatrixN N)) := by
    refine Function.LeftInverse.injective (g := singleKrausMap (F.physicalCoordinateMatrixN N)ᴴ)
      fun X ↦ ?_
    simp only [singleKrausMap_apply, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [hiso, Matrix.mul_one, ← Matrix.mul_assoc, hiso, Matrix.one_mul]
  apply hinj
  rw [F.physicalCoordinateMatrixN_mpo, F.mpo_sectorCoordinateTensor_eq_product_sectorBond hN,
    F.physicalCoordinateMatrixN_product_physicalBond (by omega)]

private theorem boundaryOperator_one_kronecker_neighboring_eq_mul_crossedSectorBond
    (F : PhysicalSectorFactorization K) (k h : Fin F.sectorCount) :
    F.boundaryOperator k h 1 ⊗ₖ F.neighboringOperator k h =
      ((1 : Matrix (BoundaryIndex F k h) (BoundaryIndex F k h) ℂ) ⊗ₖ
        F.neighboringOperator k h) * F.crossedSectorBond k h := by
  rw [crossedSectorBond, ← Matrix.mul_kronecker_mul]
  simp only [Matrix.one_mul, Matrix.mul_one]
  congr 1
  ext x y
  simp [boundaryOperator_apply, neighboringOperator_apply,
    Matrix.reindex_apply, Matrix.one_apply, mul_comm]

/-- The two-site sector-coordinate MPO is the product of the ordinary bond
and its oppositely oriented cyclic translate.

Source: arXiv:1606.00608, Appendix C.2, Proposition C.8, lines
1581--1593. -/
private theorem physClose2_sectorCoordinateTensor_one_eq_bond_mul_crossed
    (F : PhysicalSectorFactorization K) :
    physClose2 F.sectorCoordinateTensor 1 =
      F.sectorCoordinateBond * swapPairMatrix F.sectorCoordinateBond := by
  apply (Matrix.reindex F.twoSiteGlobalRegroupEquiv
    F.twoSiteGlobalRegroupEquiv).injective
  have horiginal :
      Matrix.reindex F.twoSiteGlobalRegroupEquiv F.twoSiteGlobalRegroupEquiv
          F.sectorCoordinateBond =
        Matrix.blockDiagonal' fun kh : Fin F.sectorCount × Fin F.sectorCount ↦
          (1 : Matrix (BoundaryIndex F kh.1 kh.2) (BoundaryIndex F kh.1 kh.2) ℂ) ⊗ₖ
            F.neighboringOperator kh.1 kh.2 := by
    simp [sectorCoordinateBond]
  rw [Matrix.reindex_mul, F.twoSiteGlobalClosure_eq,
    F.reindex_swapPairMatrix_sectorCoordinateBond, horiginal, ← Matrix.blockDiagonal'_mul]
  congr 1
  funext kh
  exact F.boundaryOperator_one_kronecker_neighboring_eq_mul_crossedSectorBond
    kh.1 kh.2

/-- At length two, the original-coordinate closure is the product of the
physical pair bond and its oppositely oriented translate.

Source: arXiv:1606.00608, Appendix C.2, Proposition C.8, lines
1581--1593. -/
private theorem physClose2_one_eq_physicalPairBond_mul_crossed
    (F : PhysicalSectorFactorization K) :
    physClose2 K 1 =
      F.physicalPairBond * swapPairMatrix F.physicalPairBond := by
  have hV : F.physicalCoordinateMatrixTwoᴴᴴ * F.physicalCoordinateMatrixTwoᴴ = 1 := by
    rw [Matrix.conjTranspose_conjTranspose, F.physicalCoordinateMatrixTwo_coisometry]
  rw [← F.physicalCoordinateMatrixTwo_conjTranspose_physClose2 1,
    F.physClose2_sectorCoordinateTensor_one_eq_bond_mul_crossed,
    Matrix.singleKrausMap_mul_of_isometry _ hV, physicalPairBond, physicalCoordinateMatrixTwo,
    swapPairMatrix_singleKraus_kronecker_self]

/-- Reindexing the length-two MPO by ordered pairs gives the two-site closure
with identity virtual boundary. -/
private theorem reindex_mpo_two_eq_physClose2_one (K : MPOTensor d D) :
    Matrix.reindex (finTwoArrowEquiv (Fin d)) (finTwoArrowEquiv (Fin d))
        (mpo K 2) =
      physClose2 K 1 := by
  ext i j
  simp [Matrix.reindex_apply, mpo_apply, mpoMatrixEntry,
    MPOTensor.evalWord, finTwoArrowEquiv, physClose2_apply]

/-- On a two-site periodic chain, the MPO is exactly the product of the two
oriented translates of the physical-sector bond.

Source: arXiv:1606.00608, Appendix C.2, Proposition C.8, lines
1581--1593. -/
private theorem mpo_two_eq_product_physicalBond
    (F : PhysicalSectorFactorization K) :
    mpo K 2 =
      (List.ofFn fun i : Fin 2 ↦
        placeAlong (X := fun _ ↦ Fin d) (ringWindow le_rfl i) F.physicalBond).prod := by
  apply (Matrix.reindex (finTwoArrowEquiv (Fin d)) (finTwoArrowEquiv (Fin d))).injective
  rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_cons,
    List.prod_nil, mul_one, Matrix.reindex_mul, reindex_mpo_two_eq_physClose2_one]
  exact F.physClose2_one_eq_physicalPairBond_mul_crossed.trans (congrArg₂ (· * ·)
    F.reindex_placeAlong_ringWindow_two_zero.symm F.reindex_placeAlong_ringWindow_two_one.symm)

/-- At every length at least two, the MPO is exactly the ordered product of
the translated physical-sector bonds.

Source: arXiv:1606.00608, Appendix C.2, Proposition C.8, lines
1581--1593.
-/
theorem mpo_eq_product_physicalBond
    (F : PhysicalSectorFactorization K) {N : ℕ} (hN : 2 ≤ N) :
    mpo K N =
      (List.ofFn fun i : Fin N ↦
        placeAlong (X := fun _ ↦ Fin d) (ringWindow hN i) F.physicalBond).prod := by
  by_cases htwo : N = 2
  · subst N
    exact F.mpo_two_eq_product_physicalBond
  · let : NeZero N := ⟨by omega⟩
    exact F.mpo_eq_product_physicalBond_of_three_le (by omega)

/-- The positive scalar in the physical-sector product realization may be
chosen to be exactly one.

Source: arXiv:1606.00608, Appendix C.2, Proposition C.8, lines
1581--1593.
-/
theorem exists_positive_scalar_mpo_eq_product_physicalBond
    (F : PhysicalSectorFactorization K) {N : ℕ} (hN : 2 ≤ N) :
    ∃ c : ℝ, 0 < c ∧
      mpo K N = (c : ℂ) •
        (List.ofFn fun i : Fin N ↦
          placeAlong (X := fun _ ↦ Fin d) (ringWindow hN i) F.physicalBond).prod := by
  refine ⟨1, by norm_num, ?_⟩
  rw [F.mpo_eq_product_physicalBond hN]
  norm_num

end MPOTensor.PhysicalSectorFactorization

end

section

open scoped ComplexOrder

open ManyBody

namespace MPOTensor.PhysicalSectorFactorization

variable {d D : ℕ} {K : MPOTensor d D}

/-- A physical-sector factorization whose neighboring contractions are
positive semidefinite determines the commuting form. The normalization scalar
at every chain length is one.

Source: arXiv:1606.00608, Appendix C.2, Proposition C.8 (`3to4`), lines
1571--1593.
-/
noncomputable def commutingForm
    (F : PhysicalSectorFactorization K)
    (hη : ∀ k h, (F.neighboringOperator k h).PosSemidef) :
    CommutingForm K where
  toCommutingBond := F.commutingBond hη
  realizes_mpo _ hN := F.exists_positive_scalar_mpo_eq_product_physicalBond hN

end MPOTensor.PhysicalSectorFactorization

end
