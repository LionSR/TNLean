/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.MPDO.CommutingForm.FixedBondProductEtaTensor
public import TNLean.MPS.MPDO.CyclicActiveSector.CyclicActiveCutStates
public import TNLean.MPS.MPDO.CyclicActiveSector.CyclicActiveFourthRegionFormula
import TNLean.MPS.MPDO.CyclicActiveSector.CyclicActiveCutRegrouping
import TNLean.MPS.MPDO.CyclicActiveSector.CyclicActiveAdjacentCoefficientExtraction
import TNLean.MPS.MPDO.Entropy.SALArbitraryCut
import QICLean.Algebra.PerronFrobenius.Idempotent
import TNLean.MPS.CanonicalForm.SimpleMPO.PhysicalSupportSALTransport
import TNLean.MPS.MPDO.CyclicActiveSector.SelectedFixedProductSectorVisibility
import TNLean.MPS.Operator.PhysicalSector.InverseMapActiveSectorRecurrence
import TNLean.MPS.Operator.PhysicalSector.SitewisePhysicalMatrix
import QICLean.Algebra.Hermitian.PositiveSemidefiniteNormalization

/-!
# Hayashi decomposition in cyclic-active coordinates

This file assembles the normalized path factors and sector probabilities into
a Hayashi quantum-Markov decomposition at every one-site cut.

**Scope restriction (cyclic-active restriction):** The one-site cut Hayashi
decompositions
`PhysicalSectorFactorization.exists_hayashiMarkovDecomposition_cyclicActiveCut_of_fourthRegion`,
`PhysicalSectorFactorization.exists_hayashiMarkovDecomposition_cyclicActiveCut_of_isSourceZCL`,
and
`CommutingForm.exists_hayashiMarkovDecomposition_selectedPhysicalCut_of_isSourceZCL`
(together with their private cut-assembly lemmas) work in physical-sector
coordinates, factor the normalized square of the trace matrix restricted to
positive-length cyclic sectors (`F.CyclicActiveSector`) after one additional
marginal replacement, and assume no injectivity, normality, or
zero-correlation-length property of the selected fixed-product tensor. The
coordinate equivalences `cyclicActiveCutLengthEquiv` and
`cyclicActiveHayashiCutEquiv` hold over arbitrary sector words without
cyclic-active restriction; the area-law theorems in section
`CyclicActiveAreaLaw` carry their own distinct markers where applicable. See
`docs/paper-gaps/cpsv16_commuting_form_to_sal.tex`.

## Reference

* arXiv:1606.00608, Appendix C.2, Proposition 4to2, lines 1606--1617.

It also contains the following results.

* `MPOTensor.PhysicalSectorFactorization.isSAL_of_isSourceZCL`,
  `MPOTensor.CommutingForm.isSAL_of_isSourceZCL`: area law from the cyclic-active Markov
  decomposition.
-/

@[expose] public section

/- These `simp` lemmas search for an `IsEmpty` instance on every index type they meet, which
dominates the elaboration of this file. -/
attribute [-simp] Finset.univ_eq_empty Fintype.card_eq_zero IsEmpty.exists_iff IsEmpty.forall_iff
  Matrix.trace_eq_zero_of_isEmpty Matrix.dotProduct_of_isEmpty

section CyclicActiveMarkovDecomposition

open scoped Matrix BigOperators ComplexOrder Kronecker

namespace MPOTensor.PhysicalSectorFactorization

universe u

variable {d D : ℕ} {K : MPOTensor d D}

/-- Reassociate the cut length `A + 1 + C` with the retained-chain length
`A + C + 1`.

Source: arXiv:1606.00608, Appendix C.2, Proposition `4to2`, lines
1614--1617. -/
noncomputable def cyclicActiveCutLengthEquiv
    (F : PhysicalSectorFactorization K) (A C : ℕ) :
    (Fin (A + C + 1) → Fin (Fintype.card F.SectorSiteIndex)) ≃
      (Fin (A + 1 + C) → Fin (Fintype.card F.SectorSiteIndex)) :=
  Equiv.arrowCongr (finCongr (show A + C + 1 = A + 1 + C by omega))
    (Equiv.refl _)

/-- The complete coordinate equivalence for the Hayashi decomposition at a
one-site cut: reassociate the length, pass to retained open-edge coordinates,
and split at the middle sector.

Source: arXiv:1606.00608, Appendix C.2, Proposition `4to2`, lines
1614--1617. -/
noncomputable def cyclicActiveHayashiCutEquiv
    (F : PhysicalSectorFactorization K) (A C : ℕ) :
    (Fin (A + 1 + C) → Fin (Fintype.card F.SectorSiteIndex)) ≃
      Σ j : Fin F.sectorCount,
        (Fin (Fintype.card F.SectorSiteIndex ^ A) × Fin (F.leftDim j)) ×
          (Fin (F.rightDim j) × Fin (Fintype.card F.SectorSiteIndex ^ C)) :=
  (F.cyclicActiveCutLengthEquiv A C).symm.trans <|
    (F.retainedOpenEdgeChainEquiv (A + C)).trans
      (F.retainedCutEquiv A C)

/-- In direct physical coordinates, the complete cut equivalence is the
tripartite split followed by the middle-site sector decomposition.

Source: arXiv:1606.00608, Appendix C.2, Proposition `4to2`, lines
1614--1617. -/
private theorem cyclicActiveHayashiCutEquiv_eq_direct
    (F : PhysicalSectorFactorization K) (A C : ℕ) :
    F.cyclicActiveHayashiCutEquiv A C =
      (tripartiteSplitEquiv
        (Fintype.card F.SectorSiteIndex) A 1 C).trans
        ((Equiv.prodCongr (Equiv.refl _)
          (Equiv.prodCongr F.sectorCoordinateMiddleEquiv
            (Equiv.refl _))).trans
          (HayashiMarkov.sigmaAssoc
            (dA := Fintype.card F.SectorSiteIndex ^ A)
            (dC := Fintype.card F.SectorSiteIndex ^ C)
            F.leftDim F.rightDim).symm) := by
  apply Equiv.ext
  intro z
  unfold cyclicActiveHayashiCutEquiv cyclicActiveCutLengthEquiv
    retainedOpenEdgeChainEquiv retainedCutEquiv
  simp only [Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.coe_refl]
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  have hcast := (F.cyclicActiveCutLengthEquiv A C).apply_symm_apply z
  exact congrArg
    (fun w ↦ (HayashiMarkov.sigmaAssoc F.leftDim F.rightDim).symm <|
      Prod.map id (Prod.map (⇑F.sectorCoordinateMiddleEquiv) id)
        (tripartiteSplitEquiv
          (Fintype.card F.SectorSiteIndex) A 1 C w)) hcast

/-- The normalized fourth-region marginal is block diagonal at an arbitrary
one-site cut, with its blocks expressed as normalized left and right states.

Source: arXiv:1606.00608, Appendix C.2, Proposition `4to2`, lines
1606--1617. -/
private theorem reindex_reducedBlockState_eq_cyclicActiveCut
    (F : PhysicalSectorFactorization K) [NeZero D]
    (hpos : ∀ q h, (F.neighboringOperator q h).PosSemidef)
    (A C : ℕ) (lam : ℝ)
    (a b : F.CyclicActiveSector → ℝ)
    (ha : ∀ q, 0 < a q) (hb : ∀ h, 0 < b h)
    (htC : 0 < Matrix.trace
      (mpo F.sectorCoordinateTensor (A + C + 4)))
    (hfour :
      Matrix.reindex (F.retainedOpenEdgeChainEquiv (A + C))
          (F.retainedOpenEdgeChainEquiv (A + C))
          (F.sectorCoordinateTensor.reducedBlockState
            (A + C + 2) (A + C + 1) (by omega)) =
        ((Matrix.trace
          (mpo F.sectorCoordinateTensor (A + C + 4)))⁻¹ : ℂ) •
          Matrix.blockDiagonal' (fun k ↦
            F.cyclicActiveFourthRegionBlock lam a b k)) :
    Matrix.reindex (F.cyclicActiveHayashiCutEquiv A C)
        (F.cyclicActiveHayashiCutEquiv A C)
        (F.sectorCoordinateTensor.reducedBlockState
          (A + C + 2) (A + 1 + C) (by omega)) =
      Matrix.blockDiagonal' (fun j : Fin F.sectorCount ↦
        (F.cyclicActiveCutProbability A C lam a b j : ℂ) •
          (F.cyclicActiveLeftCutState A lam b j ⊗ₖ
            F.cyclicActiveRightCutState C a j)) := by
  classical
  let L := fun j : Fin F.sectorCount ↦ F.cyclicActiveLeftCutRaw A lam b j
  let R := fun j : Fin F.sectorCount ↦ F.cyclicActiveRightCutRaw C a j
  have hL (j : Fin F.sectorCount) : (L j).PosSemidef :=
    F.cyclicActiveLeftCutRaw_posSemidef A hpos lam b (fun h ↦ (hb h).le) j
  have hR (j : Fin F.sectorCount) : (R j).PosSemidef :=
    F.cyclicActiveRightCutRaw_posSemidef C hpos a (fun q ↦ (ha q).le) j
  let xL := F.cyclicActiveLeftCutFallback A
  let xR := F.cyclicActiveRightCutFallback C
  let ρL := F.cyclicActiveLeftCutState A lam b
  let ρR := F.cyclicActiveRightCutState C a
  let t := F.cyclicActiveCutNormalization A C
  have htEq : Matrix.trace (mpo F.sectorCoordinateTensor (A + C + 4)) =
      (t : ℂ) := by
    apply Complex.ext
    · rfl
    · simpa [t, cyclicActiveCutNormalization] using
        (Complex.lt_def.mp htC).2.symm
  let p := F.cyclicActiveCutProbability A C lam a b
  have hcast :
      Matrix.reindex (F.cyclicActiveCutLengthEquiv A C).symm
          (F.cyclicActiveCutLengthEquiv A C).symm
          (F.sectorCoordinateTensor.reducedBlockState
            (A + C + 2) (A + 1 + C) (by omega)) =
        F.sectorCoordinateTensor.reducedBlockState
          (A + C + 2) (A + C + 1) (by omega) := by
    ext W W'
    have h := reducedBlockState_cast F.sectorCoordinateTensor
      (N := A + C + 2) (k := A + C + 1) (k' := A + 1 + C)
      (h := show A + 1 + C = A + C + 1 by omega)
      (hk := by omega) W W'
    change F.sectorCoordinateTensor.reducedBlockState
        (A + C + 2) (A + 1 + C) _
          (F.cyclicActiveCutLengthEquiv A C W)
          (F.cyclicActiveCutLengthEquiv A C W') = _
    have hW : F.cyclicActiveCutLengthEquiv A C W = W ∘ Fin.cast
        (show A + 1 + C = A + C + 1 by omega) := by
      funext i
      rfl
    have hW' : F.cyclicActiveCutLengthEquiv A C W' = W' ∘ Fin.cast
        (show A + 1 + C = A + C + 1 by omega) := by
      funext i
      rfl
    rw [hW, hW']
    exact h.symm
  have hcut :
      Matrix.reindex (F.cyclicActiveHayashiCutEquiv A C)
          (F.cyclicActiveHayashiCutEquiv A C)
          (F.sectorCoordinateTensor.reducedBlockState
            (A + C + 2) (A + 1 + C) (by omega)) =
        ((Matrix.trace (mpo F.sectorCoordinateTensor (A + C + 4)))⁻¹ : ℂ) •
          Matrix.blockDiagonal' (fun j : Fin F.sectorCount ↦ L j ⊗ₖ R j) := by
    have hecomp :
        Matrix.reindex (F.cyclicActiveHayashiCutEquiv A C)
            (F.cyclicActiveHayashiCutEquiv A C)
            (F.sectorCoordinateTensor.reducedBlockState
              (A + C + 2) (A + 1 + C) (by omega)) =
          Matrix.reindex
            ((F.retainedOpenEdgeChainEquiv (A + C)).trans
              (F.retainedCutEquiv A C))
            ((F.retainedOpenEdgeChainEquiv (A + C)).trans
              (F.retainedCutEquiv A C))
            (Matrix.reindex (F.cyclicActiveCutLengthEquiv A C).symm
              (F.cyclicActiveCutLengthEquiv A C).symm
              (F.sectorCoordinateTensor.reducedBlockState
                (A + C + 2) (A + 1 + C) (by omega))) := by
      ext x y
      simp only [cyclicActiveHayashiCutEquiv, Matrix.reindex_apply]
      rfl
    rw [hecomp, hcast]
    have hraw := F.reindex_cyclicActiveFourthRegionBlock_eq_cutRaw
      A C lam a b
    ext x y
    have hf := congrFun (congrFun hfour
      ((F.retainedCutEquiv A C).symm x))
      ((F.retainedCutEquiv A C).symm y)
    calc
      _ = ((Matrix.trace
          (mpo F.sectorCoordinateTensor (A + C + 4)))⁻¹ : ℂ) *
          Matrix.reindex (F.retainedCutEquiv A C)
            (F.retainedCutEquiv A C)
            (Matrix.blockDiagonal' (fun k ↦
              F.cyclicActiveFourthRegionBlock lam a b k)) x y := by
        simpa [Matrix.reindex_apply] using hf
      _ = _ := by
        rw [hraw]
        rfl
  rw [hcut]
  ext ⟨j, x⟩ ⟨j', y⟩
  change ((Matrix.trace
      (mpo F.sectorCoordinateTensor (A + C + 4)))⁻¹ : ℂ) *
        Matrix.blockDiagonal' (fun j : Fin F.sectorCount ↦ L j ⊗ₖ R j)
          ⟨j, x⟩ ⟨j', y⟩ =
      Matrix.blockDiagonal' (fun j : Fin F.sectorCount ↦
        (p j : ℂ) • (ρL j ⊗ₖ ρR j)) ⟨j, x⟩ ⟨j', y⟩
  by_cases hj : j = j'
  · subst j'
    rw [Matrix.blockDiagonal'_apply_eq, Matrix.blockDiagonal'_apply_eq]
    have hkr := Matrix.kronecker_eq_trace_re_mul_normalized
      (xL j) (xR j) (hL j) (hR j)
    rw [hkr]
    dsimp only [ρL, ρR, p, t, L, R, xL, xR,
      cyclicActiveLeftCutState, cyclicActiveRightCutState,
      cyclicActiveCutProbability]
    rw [Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
    rw [htEq]
    rw [← Complex.ofReal_inv]
    push_cast
    rw [show F.cyclicActiveCutNormalization A C = t by rfl]
    ring
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ hj,
      Matrix.blockDiagonal'_apply_ne _ _ _ hj]
    exact mul_zero _

/-- Each normalized left cut block is a density matrix.

Source: arXiv:1606.00608, Appendix C.2, Proposition `4to2`, lines
1614--1617. -/
private theorem cyclicActiveLeftCutState_isDensity
    (F : PhysicalSectorFactorization K)
    (hpos : ∀ q h, (F.neighboringOperator q h).PosSemidef)
    (A : ℕ) (lam : ℝ) (b : F.CyclicActiveSector → ℝ)
    (hb : ∀ h, 0 < b h) (j : Fin F.sectorCount) :
    (F.cyclicActiveLeftCutState A lam b j).PosSemidef ∧
      (F.cyclicActiveLeftCutState A lam b j).trace = 1 := by
  have hL := F.cyclicActiveLeftCutRaw_posSemidef
    A hpos lam b (fun h ↦ (hb h).le) j
  exact ⟨Matrix.normalizePosSemidef_posSemidef
      (F.cyclicActiveLeftCutFallback A j) hL,
    Matrix.normalizePosSemidef_trace
      (F.cyclicActiveLeftCutFallback A j) hL⟩

/-- Each normalized right cut block is a density matrix.

Source: arXiv:1606.00608, Appendix C.2, Proposition `4to2`, lines
1614--1617. -/
private theorem cyclicActiveRightCutState_isDensity
    (F : PhysicalSectorFactorization K)
    (hpos : ∀ q h, (F.neighboringOperator q h).PosSemidef)
    (C : ℕ) (a : F.CyclicActiveSector → ℝ)
    (ha : ∀ q, 0 < a q) (j : Fin F.sectorCount) :
    (F.cyclicActiveRightCutState C a j).PosSemidef ∧
      (F.cyclicActiveRightCutState C a j).trace = 1 := by
  have hR := F.cyclicActiveRightCutRaw_posSemidef
    C hpos a (fun q ↦ (ha q).le) j
  exact ⟨Matrix.normalizePosSemidef_posSemidef
      (F.cyclicActiveRightCutFallback C j) hR,
    Matrix.normalizePosSemidef_trace
      (F.cyclicActiveRightCutFallback C j) hR⟩

/-- The cyclic-active cut coefficients are nonnegative.

Source: arXiv:1606.00608, Appendix C.2, Proposition `4to2`, lines
1614--1617. -/
private theorem cyclicActiveCutProbability_nonneg
    (F : PhysicalSectorFactorization K) [NeZero D]
    (hpos : ∀ q h, (F.neighboringOperator q h).PosSemidef)
    (A C : ℕ) (lam : ℝ)
    (a b : F.CyclicActiveSector → ℝ)
    (ha : ∀ q, 0 < a q) (hb : ∀ h, 0 < b h)
    (htC : 0 < Matrix.trace
      (mpo F.sectorCoordinateTensor (A + C + 4)))
    (j : Fin F.sectorCount) :
    0 ≤ F.cyclicActiveCutProbability A C lam a b j := by
  have ht : 0 < F.cyclicActiveCutNormalization A C := by
    simpa [cyclicActiveCutNormalization] using (Complex.lt_def.mp htC).1
  have hL := F.cyclicActiveLeftCutRaw_posSemidef
    A hpos lam b (fun h ↦ (hb h).le) j
  have hR := F.cyclicActiveRightCutRaw_posSemidef
    C hpos a (fun q ↦ (ha q).le) j
  exact mul_nonneg
    (mul_nonneg (inv_nonneg.mpr ht.le)
      (Complex.nonneg_iff.mp hL.trace_nonneg).1)
    (Complex.nonneg_iff.mp hR.trace_nonneg).1

/-- The cyclic-active cut coefficients have total mass one.

Source: arXiv:1606.00608, Appendix C.2, Proposition `4to2`, lines
1614--1617. -/
private theorem sum_cyclicActiveCutProbability_eq_one
    (F : PhysicalSectorFactorization K) [NeZero D]
    (hpos : ∀ q h, (F.neighboringOperator q h).PosSemidef)
    (A C : ℕ) (lam : ℝ)
    (a b : F.CyclicActiveSector → ℝ)
    (ha : ∀ q, 0 < a q) (hb : ∀ h, 0 < b h)
    (htraceShort : Matrix.trace
      (mpo F.sectorCoordinateTensor (A + C + 2)) ≠ 0)
    (hnormalized :
      Matrix.reindex (F.cyclicActiveHayashiCutEquiv A C)
          (F.cyclicActiveHayashiCutEquiv A C)
          (F.sectorCoordinateTensor.reducedBlockState
            (A + C + 2) (A + 1 + C) (by omega)) =
        Matrix.blockDiagonal' (fun j : Fin F.sectorCount ↦
          (F.cyclicActiveCutProbability A C lam a b j : ℂ) •
            (F.cyclicActiveLeftCutState A lam b j ⊗ₖ
              F.cyclicActiveRightCutState C a j))) :
    ∑ j : Fin F.sectorCount,
      F.cyclicActiveCutProbability A C lam a b j = 1 := by
  have hstateTrace : Matrix.trace
      (F.sectorCoordinateTensor.reducedBlockState
        (A + C + 2) (A + 1 + C) (by omega)) = 1 :=
    MPOTensor.reducedBlockState_trace F.sectorCoordinateTensor
      (A + C + 2) (A + 1 + C) (by omega) htraceShort
  have htr := congrArg Matrix.trace hnormalized
  rw [Matrix.trace_reindex, hstateTrace, Matrix.trace_blockDiagonal'] at htr
  simp_rw [Matrix.trace_smul, Matrix.trace_kronecker,
    (F.cyclicActiveLeftCutState_isDensity hpos A lam b hb _).2,
    (F.cyclicActiveRightCutState_isDensity hpos C a ha _).2,
    mul_one] at htr
  have hpR := congrArg Complex.re htr.symm
  simpa using hpR

/-- After the direct middle-site sector decomposition, the cyclic-active cut
block matrix is the Hayashi block state.

Source: arXiv:1606.00608, Appendix C.2, Proposition `4to2`, lines
1614--1617. -/
private theorem cyclicActiveCut_transported_state_eq
    (F : PhysicalSectorFactorization K) (A C : ℕ) (lam : ℝ)
    (a b : F.CyclicActiveSector → ℝ)
    (hnormalized :
      Matrix.reindex (F.cyclicActiveHayashiCutEquiv A C)
          (F.cyclicActiveHayashiCutEquiv A C)
          (F.sectorCoordinateTensor.reducedBlockState
            (A + C + 2) (A + 1 + C) (by omega)) =
        Matrix.blockDiagonal' (fun j : Fin F.sectorCount ↦
          (F.cyclicActiveCutProbability A C lam a b j : ℂ) •
            (F.cyclicActiveLeftCutState A lam b j ⊗ₖ
              F.cyclicActiveRightCutState C a j))) :
    Matrix.reindex
        (HayashiMarkov.abcEquiv F.sectorCoordinateMiddleEquiv)
        (HayashiMarkov.abcEquiv F.sectorCoordinateMiddleEquiv)
        ((F.sectorCoordinateTensor.reducedBlockState
          (A + C + 2) (A + 1 + C) (by omega)).submatrix
            (tripartiteSplitEquiv
              (Fintype.card F.SectorSiteIndex) A 1 C).symm
            (tripartiteSplitEquiv
              (Fintype.card F.SectorSiteIndex) A 1 C).symm) =
      HayashiMarkov.blockState F.leftDim F.rightDim
        (F.cyclicActiveCutProbability A C lam a b)
        (F.cyclicActiveLeftCutState A lam b)
        (F.cyclicActiveRightCutState C a) := by
  have hassoc := congrArg
    (Matrix.reindex
      (HayashiMarkov.sigmaAssoc
        (dA := Fintype.card F.SectorSiteIndex ^ A)
        (dC := Fintype.card F.SectorSiteIndex ^ C)
        F.leftDim F.rightDim)
      (HayashiMarkov.sigmaAssoc
        (dA := Fintype.card F.SectorSiteIndex ^ A)
        (dC := Fintype.card F.SectorSiteIndex ^ C)
        F.leftDim F.rightDim)) hnormalized
  have heq :
      (⇑(F.cyclicActiveHayashiCutEquiv A C).symm ∘
        ⇑(HayashiMarkov.sigmaAssoc
          (dA := Fintype.card F.SectorSiteIndex ^ A)
          (dC := Fintype.card F.SectorSiteIndex ^ C)
          F.leftDim F.rightDim).symm) =
        (⇑(tripartiteSplitEquiv
          (Fintype.card F.SectorSiteIndex) A 1 C).symm ∘
          Prod.map id
            (Prod.map (⇑F.sectorCoordinateMiddleEquiv.symm) id)) := by
    have heDirect := F.cyclicActiveHayashiCutEquiv_eq_direct A C
    rw [heDirect]
    rfl
  ext x y
  have hxy := congrFun (congrFun hassoc x) y
  have hx := congrFun heq x
  have hy := congrFun heq y
  simp only [Function.comp_apply] at hx hy
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply] at hxy
  rw [hx, hy] at hxy
  simpa [HayashiMarkov.blockState, HayashiMarkov.abcEquiv] using hxy

/-- Assemble a Hayashi decomposition from an explicit positive factorization
of the normalized two-step cyclic-active coefficient and the corresponding
fourth-region formula.

Source: arXiv:1606.00608, Appendix C.2, Proposition `4to2`, lines
1606--1617. -/
theorem exists_hayashiMarkovDecomposition_cyclicActiveCut_of_fourthRegion
    (F : PhysicalSectorFactorization K) [NeZero D]
    (hpos : ∀ q h, (F.neighboringOperator q h).PosSemidef)
    (A C : ℕ) (lam : ℝ)
    (a b : F.CyclicActiveSector → ℝ)
    (ha : ∀ q, 0 < a q) (hb : ∀ h, 0 < b h)
    (htC : 0 < Matrix.trace
      (mpo F.sectorCoordinateTensor (A + C + 4)))
    (htraceShort : Matrix.trace
      (mpo F.sectorCoordinateTensor (A + C + 2)) ≠ 0)
    (hfour :
      Matrix.reindex (F.retainedOpenEdgeChainEquiv (A + C))
          (F.retainedOpenEdgeChainEquiv (A + C))
          (F.sectorCoordinateTensor.reducedBlockState
            (A + C + 2) (A + C + 1) (by omega)) =
        ((Matrix.trace
          (mpo F.sectorCoordinateTensor (A + C + 4)))⁻¹ : ℂ) •
          Matrix.blockDiagonal' (fun k ↦
            F.cyclicActiveFourthRegionBlock lam a b k)) :
    let ρ_ABC :=
      (F.sectorCoordinateTensor.reducedBlockState
        (A + C + 2) (A + 1 + C) (by omega)).submatrix
          (tripartiteSplitEquiv
            (Fintype.card F.SectorSiteIndex) A 1 C).symm
          (tripartiteSplitEquiv
            (Fintype.card F.SectorSiteIndex) A 1 C).symm
    Nonempty (HayashiMarkovDecomposition ρ_ABC) := by
  classical
  dsimp only
  have hnormalized :=
    F.reindex_reducedBlockState_eq_cyclicActiveCut
      hpos A C lam a b ha hb htC hfour
  have hp_sum :=
    F.sum_cyclicActiveCutProbability_eq_one
      hpos A C lam a b ha hb htraceShort hnormalized
  refine ⟨{
    m := F.sectorCount
    dL := F.leftDim
    dR := F.rightDim
    decompB := F.sectorCoordinateMiddleEquiv
    U_B := 1
    p := F.cyclicActiveCutProbability A C lam a b
    hp_nonneg := F.cyclicActiveCutProbability_nonneg
      hpos A C lam a b ha hb htC
    hp_sum := hp_sum
    ρ_left := F.cyclicActiveLeftCutState A lam b
    ρ_right := F.cyclicActiveRightCutState C a
    hρ_left_dm := F.cyclicActiveLeftCutState_isDensity hpos A lam b hb
    hρ_right_dm := F.cyclicActiveRightCutState_isDensity hpos C a ha
    h_state := ?_ }⟩
  simpa [HayashiMarkov.liftB] using
    F.cyclicActiveCut_transported_state_eq A C lam a b hnormalized

/-- Source zero correlation length gives an explicit quantum-Markov
decomposition at every one-site cut of the fourth-region marginal.

Source: arXiv:1606.00608, Appendix C.2, Proposition `4to2`, lines
1606--1617. -/
theorem exists_hayashiMarkovDecomposition_cyclicActiveCut_of_isSourceZCL
    (F : PhysicalSectorFactorization K)
    (hK : Kraus.IsInjective K)
    (hpos : ∀ q h, (F.neighboringOperator q h).PosSemidef)
    (hZCL : IsSourceZCL K) (A C : ℕ) :
    let ρ_ABC :=
      (F.sectorCoordinateTensor.reducedBlockState
        (A + C + 2) (A + 1 + C) (by omega)).submatrix
          (tripartiteSplitEquiv
            (Fintype.card F.SectorSiteIndex) A 1 C).symm
          (tripartiteSplitEquiv
            (Fintype.card F.SectorSiteIndex) A 1 C).symm
    Nonempty (HayashiMarkovDecomposition ρ_ABC) := by
  have : NeZero D := ⟨hZCL.bondDim_ne_zero⟩
  classical
  dsimp only
  obtain ⟨lam, _, a, b, ha, hb, _, hfour⟩ :=
    F.exists_cyclicActiveFourthRegion_formula_of_isSourceZCL
      hK hpos hZCL (A + C)
  have htC : 0 < Matrix.trace
      (mpo F.sectorCoordinateTensor (A + C + 4)) :=
    F.trace_mpo_sectorCoordinateTensor_pos_of_isSourceZCL hpos hZCL (by omega)
  have htraceShort : Matrix.trace
      (mpo F.sectorCoordinateTensor (A + C + 2)) ≠ 0 :=
    ne_of_gt (F.trace_mpo_sectorCoordinateTensor_pos_of_isSourceZCL
      hpos hZCL (by omega))
  exact F.exists_hayashiMarkovDecomposition_cyclicActiveCut_of_fourthRegion
    hpos A C lam a b ha hb htC htraceShort hfour

end MPOTensor.PhysicalSectorFactorization

namespace MPOTensor.CommutingForm

variable {d D : ℕ} {K : MPOTensor d D}

/-- The fixed positive-bond representative selected from an injective source
with zero correlation length yields a Hayashi decomposition at every
one-site cut of the source tensor in the selected physical coordinates.

Source: arXiv:1606.00608, Appendix C.2, Proposition `4to2`, lines
1597--1619. -/
theorem exists_hayashiMarkovDecomposition_selectedPhysicalCut_of_isSourceZCL
    (hK : Kraus.IsInjective K) (data : CommutingForm K)
    (hZCL : IsSourceZCL K)
    (A C : ℕ) :
    let F :=
      data.fixedProductTensorDataPhysicalSectorFactorization
    let M :=
      PhysicalSectorFactorization.changePhysicalBasis
        F.physicalCoordinateMatrix K
    let ρ_ABC :=
      (MPOTensor.reducedBlockState M
        (A + C + 2) (A + 1 + C) (by omega)).submatrix
          (tripartiteSplitEquiv
            (Fintype.card F.SectorSiteIndex) A 1 C).symm
          (tripartiteSplitEquiv
            (Fintype.card F.SectorSiteIndex) A 1 C).symm
    Nonempty (HayashiMarkovDecomposition ρ_ABC) := by
  classical
  let F :=
    data.fixedProductTensorDataPhysicalSectorFactorization
  let U := F.physicalCoordinateMatrix
  let M := PhysicalSectorFactorization.changePhysicalBasis U K
  have hpos : ∀ q h, (F.neighboringOperator q h).PosSemidef :=
    data.fixedProductTensorDataPhysicalSectorFactorization_neighboring_pos
  have hreach : ∀ q h : F.CyclicActiveSector,
      Relation.ReflTransGen
        (fun a b : F.CyclicActiveSector ↦ F.neighboringOperator a b ≠ 0) q h := by
    intro q h
    exact data.selectedFixedProduct_cyclicActive_reflTransGen_neighboringOperator_ne_zero
      hK q h
  have hmarg : ∀ L, 0 < L →
      F.sectorCoordinateTensor.reducedBlockState (L + 2) L (by omega) =
        F.sectorCoordinateTensor.reducedBlockState (L + 1) L (by omega) := by
    intro L hL
    exact data.selectedFixedProduct_reducedBlockState_succ_succ_eq_succ_of_isSourceZCL
      hZCL L hL
  have htrace : ∀ N, 2 ≤ N → ∃ z : ℝ, 0 < z ∧
      Matrix.trace (mpo F.sectorCoordinateTensor N) = (z : ℂ) := by
    intro N hN
    exact data.exists_pos_trace_mpo_selectedFixedProduct_of_isSourceZCL hZCL N hN
  obtain ⟨lam, hlam, hpow⟩ :=
    data.exists_normalized_selectedFixedProduct_cyclicActiveSectorTraceMatrix_pow_two_eq_pow_three
      hK hZCL
  have hTtwo : ∀ q h, 0 < (F.cyclicActiveSectorTraceMatrix ^ 2) q h :=
    F.cyclicActiveSectorTraceMatrix_pow_two_pos_of_adjacent_marginals
      hpos hreach hmarg htrace
  let : NeZero D := ⟨hZCL.bondDim_ne_zero⟩
  let : Nonempty F.CyclicActiveSector := by
    obtain ⟨c₂, _, h₂⟩ :=
      data.exists_positive_scalar_mpo_changePhysicalBasis_eq_smul_selected 2 (by omega)
    have hspan :=
      F.cyclicActiveOriginalOneSiteMatrixFamily_span_eq_top hK (c₂ : ℂ) h₂
    cases isEmpty_or_nonempty F.CyclicActiveSector with
    | inr hnonempty => exact hnonempty
    | inl hempty =>
        let : IsEmpty F.CyclicActiveSector := hempty
        have hbot :
            Submodule.span ℂ
                (Set.range (F.cyclicActiveOriginalOneSiteMatrixFamily K)) =
              (⊥ : Submodule ℂ (Matrix (Fin D) (Fin D) ℂ)) := by
          rw [Set.range_eq_empty, Submodule.span_empty]
        have htopbot :
            (⊤ : Submodule ℂ (Matrix (Fin D) (Fin D) ℂ)) = ⊥ := by
          rw [← hspan, hbot]
        have hone :
            (1 : Matrix (Fin D) (Fin D) ℂ) ∈
              (⊥ : Submodule ℂ (Matrix (Fin D) (Fin D) ℂ)) := by
          rw [← htopbot]
          exact Submodule.mem_top
        simp at hone
  have hprimitive :
      Matrix.IsPrimitive (lam⁻¹ • F.cyclicActiveSectorTraceMatrix) := by
    refine ⟨?_, 2, by omega, ?_⟩
    · intro q h
      rw [Matrix.smul_apply]
      exact mul_nonneg (inv_nonneg.mpr hlam.le)
        (F.activeSectorTraceMatrix_nonneg F.cyclicActiveWeight hpos q h)
    · intro q h
      rw [smul_pow, Matrix.smul_apply]
      exact mul_pos (pow_pos (inv_pos.mpr hlam) 2) (hTtwo q h)
  obtain ⟨a, b, ha, hb, hab, _⟩ :=
    hprimitive.exists_pos_pow_two_eq_vecMulVec_of_pow_two_eq_pow_three hpow
  have hthree :=
    F.reindex_reducedBlockState_add_three_eq_cyclicActiveFourthRegionBlock
      (A + C) hpos lam hlam a b hab
  have hmargThree :=
    data.selectedFixedProduct_reducedBlockState_add_three_eq_succ_of_isSourceZCL
      hZCL (A + C + 1) (by omega)
  have hfour :
      Matrix.reindex (F.retainedOpenEdgeChainEquiv (A + C))
          (F.retainedOpenEdgeChainEquiv (A + C))
          (F.sectorCoordinateTensor.reducedBlockState
            (A + C + 2) (A + C + 1) (by omega)) =
        ((Matrix.trace
          (mpo F.sectorCoordinateTensor (A + C + 4)))⁻¹ : ℂ) •
          Matrix.blockDiagonal' (fun k ↦
            F.cyclicActiveFourthRegionBlock lam a b k) := by
    rw [← hmargThree]
    exact hthree
  obtain ⟨zLong, hzLong, htraceLong⟩ := htrace (A + C + 4) (by omega)
  obtain ⟨zShort, hzShort, htraceShort⟩ := htrace (A + C + 2) (by omega)
  have htC : 0 < Matrix.trace
      (mpo F.sectorCoordinateTensor (A + C + 4)) := by
    rw [htraceLong]
    exact_mod_cast hzLong
  have htShort : Matrix.trace
      (mpo F.sectorCoordinateTensor (A + C + 2)) ≠ 0 := by
    rw [htraceShort]
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt hzShort)
  have hselectedMarkov :=
    letI : NeZero data.fixedProductTensorData.bondDim :=
      ⟨Nat.ne_of_gt data.fixedProductTensorData.bondDim_pos⟩
    F.exists_hayashiMarkovDecomposition_cyclicActiveCut_of_fourthRegion
      hpos A C lam a b ha hb htC htShort hfour
  have hstate :
      MPOTensor.reducedBlockState M (A + C + 2) (A + 1 + C) (by omega) =
        F.sectorCoordinateTensor.reducedBlockState
          (A + C + 2) (A + 1 + C) (by omega) :=
    (data.selectedFixedProduct_reducedBlockState_eq_changePhysicalBasis
      (A + C + 2) (A + 1 + C) (by omega) (by omega)).symm
  dsimp only
  rw [hstate]
  exact hselectedMarkov

end MPOTensor.CommutingForm

end CyclicActiveMarkovDecomposition

section CyclicActiveAreaLaw

/-!
## Area law from the cyclic-active Markov decomposition

This file transports the all-cut quantum-Markov decomposition in physical-sector
coordinates back to the original physical basis.  It also proves the
source-faithful fixed-bond implication from source zero correlation length to
saturation of the area law.

### Reference

* arXiv:1606.00608, Appendix C.2, Proposition `4to2`, lines 1597--1619.
-/

open scoped Matrix ComplexOrder

namespace MPOTensor.PhysicalSectorFactorization

variable {d D : ℕ} {K : MPOTensor d D}

/-- A positive physical-sector factorization with source zero correlation
length saturates the area law.

Source: arXiv:1606.00608, Appendix C.2, Proposition `4to2`, lines
1597--1619.

**Scope restriction (physical-sector factorization):** The theorem assumes the
physical-sector factorization and positivity of its neighboring operators.
It is therefore a conditional explicit-factorization result, rather than the
source proposition by itself. The source-faithful implication from a
translation-invariant commuting bond is
`CommutingForm.isSAL_of_isSourceZCL`; see
`docs/paper-gaps/cpsv16_commuting_form_to_sal.tex`. -/
theorem isSAL_of_isSourceZCL (F : PhysicalSectorFactorization K)
    (hK : Kraus.IsInjective K)
    (hpos : ∀ q h, (F.neighboringOperator q h).PosSemidef)
    (hZCL : IsSourceZCL K) : IsSAL K := by
  have : NeZero D := ⟨hZCL.bondDim_ne_zero⟩
  have hMpdo : IsMPDO F.sectorCoordinateTensor := by
    intro N hN
    let : NeZero N := ⟨ne_of_gt hN⟩
    exact F.mpo_sectorCoordinateTensor_posSemidef hpos
  have htrace : ∀ N, 0 < N → Matrix.trace
      (mpo F.sectorCoordinateTensor N) ≠ 0 := by
    intro N hN
    exact ne_of_gt
      (F.trace_mpo_sectorCoordinateTensor_pos_of_isSourceZCL hpos hZCL hN)
  have hCoordinateSAL : IsSAL F.sectorCoordinateTensor := by
    apply isSAL_of_quantumMarkovDecomposition_tripartite_m
      F.sectorCoordinateTensor hMpdo htrace
    intro N m hm1 hmN
    dsimp only
    have hlength : (m - 1) + (N - m - 1) + 2 = N := by omega
    convert
      F.exists_hayashiMarkovDecomposition_cyclicActiveCut_of_isSourceZCL
        hK hpos hZCL (m - 1) (N - m - 1) using 1
    congr 1
    ext x y
    simp only [Matrix.submatrix_apply, hlength]
  apply isSAL_of_changePhysicalBasis_isSAL_of_isometry
    F.physicalCoordinateMatrix F.physicalCoordinateMatrix_isometry K
  rw [← F.sectorCoordinateTensor_eq_changePhysicalBasis]
  exact hCoordinateSAL

end MPOTensor.PhysicalSectorFactorization

namespace MPOTensor.CommutingForm

variable {d D : ℕ} {K : MPOTensor d D}

/-- An injective tensor generating matrix-product density operators, with a
fixed translation-invariant positive commuting-bond presentation and source
zero correlation length, saturates the area law.

Source: arXiv:1606.00608, Appendix C.2, Proposition `4to2`, lines
1597--1619.

**Local fix (cyclic-active two-step coefficient):** The argument at source
lines 1613--1616 uses an invalid one-step inference that the neighboring trace
matrix has rank one. This proof instead uses the documented positive rank-one
factorization of the cyclic-active two-step coefficient and transports the
resulting normalized marginals from the selected fixed-product tensor to the
source tensor. See
`docs/paper-gaps/cpsv16_commuting_form_to_sal.tex`. -/
theorem isSAL_of_isSourceZCL
    (hMPDO : IsMPDO K) (hK : Kraus.IsInjective K)
    (data : CommutingForm K) (hZCL : IsSourceZCL K) :
    IsSAL K := by
  let F :=
    data.fixedProductTensorDataPhysicalSectorFactorization
  let U := F.physicalCoordinateMatrix
  let M := PhysicalSectorFactorization.changePhysicalBasis U K
  have hMMPDO : IsMPDO M := by
    intro N hN
    dsimp only [M]
    rw [← singleKrausMap_piKronecker_mpo]
    exact (hMPDO N hN).mul_mul_conjTranspose_same
      (Matrix.piKronecker fun _ : Fin N ↦ U)
  have hMtrace : ∀ N, 0 < N → Matrix.trace (mpo M N) ≠ 0 := by
    intro N hN
    dsimp only [M, U]
    rw [trace_mpo_changePhysicalBasis_of_isometry
      F.physicalCoordinateMatrix F.physicalCoordinateMatrix_isometry]
    exact trace_mpo_ne_zero_of_isSourceZCL K hZCL hN
  have hMSAL : IsSAL M := by
    apply isSAL_of_quantumMarkovDecomposition_tripartite_m M hMMPDO hMtrace
    intro N m hm1 hmN
    dsimp only
    have hlength : (m - 1) + (N - m - 1) + 2 = N := by omega
    convert
      data.exists_hayashiMarkovDecomposition_selectedPhysicalCut_of_isSourceZCL
        hK hZCL (m - 1) (N - m - 1) using 1
    congr 1
    ext x y
    simp only [Matrix.submatrix_apply, hlength, M, U, F]
  apply isSAL_of_changePhysicalBasis_isSAL_of_isometry
    U F.physicalCoordinateMatrix_isometry K
  exact hMSAL

end MPOTensor.CommutingForm

namespace MPOTensor

variable {d D : ℕ}

/-- For an injective tensor generating matrix-product density operators with source
zero correlation length, saturation of the area law is equivalent to the commuting
form: one positive two-site bond with commuting translates whose product is
proportional to the operator at every chain length.

Source: arXiv:1606.00608, Appendix C.2, line 1567 (the announced equivalence),
Proposition C.8 (`3to4`), lines 1569--1594, and Proposition `4to2`, lines
1597--1619. The local fixes of the two directions are recorded in
`docs/paper-gaps/cpsv16_commuting_form_to_sal.tex`. -/
theorem isSAL_iff_nonempty_commutingForm (K : MPOTensor d D) (hMPDO : IsMPDO K)
    (hK : Kraus.IsInjective K) (hZCL : IsSourceZCL K) :
    IsSAL K ↔ Nonempty (CommutingForm K) :=
  ⟨nonempty_commutingForm_of_isSAL K hK, fun ⟨data⟩ ↦
    data.isSAL_of_isSourceZCL hMPDO hK hZCL⟩

end MPOTensor

end CyclicActiveAreaLaw
