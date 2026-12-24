/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.MPDO.CommutingForm.FixedBondProductEtaTensor
public import TNLean.MPS.MPDO.CyclicActiveSector.CyclicActiveFourthRegionFormula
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

This file gives a Hayashi quantum-Markov decomposition of the fourth-region marginal at every
one-site cut. In sector coordinates an entry of the marginal is a product over the edges of the
open chain, times one factor at each end. An edge sees only the right coordinate of its first site
and the left coordinate of its second, so at the middle site the product splits into a left and a
right factor for each sector. Each factor is an entrywise product of positive semidefinite
matrices, hence positive semidefinite by the Schur product theorem.

**Scope restriction (cyclic-active restriction):** The one-site cut Hayashi
decompositions
`PhysicalSectorFactorization.exists_hayashiMarkovDecomposition_cyclicActiveCut_of_fourthRegion`,
`PhysicalSectorFactorization.exists_hayashiMarkovDecomposition_cyclicActiveCut_of_isSourceZCL`,
and
`CommutingForm.exists_hayashiMarkovDecomposition_selectedPhysicalCut_of_isSourceZCL`
(together with their private lemmas) work in physical-sector
coordinates, factor the normalized square of the trace matrix restricted to
positive-length cyclic sectors (`F.CyclicActiveSector`) after one additional
marginal replacement, and assume no injectivity, normality, or
zero-correlation-length property of the selected fixed-product tensor. The
area-law theorems in section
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

open scoped Matrix BigOperators ComplexOrder Kronecker

section PositiveBlockProduct

/-- A tripartite matrix of trace one which is a direct sum of products of positive matrices on
`A ⊗ B_jᴸ` and `B_jᴿ ⊗ C` has a Hayashi decomposition: divide each factor by its trace.

Source: Hayden--Jozsa--Petz--Winter, Commun. Math. Phys. 246 (2004), Theorem 6. -/
private theorem nonempty_hayashiMarkovDecomposition_of_blocks
    {dA dB dC m : ℕ} {dL dR : Fin m → ℕ}
    (ρ : Matrix (Fin dA × Fin dB × Fin dC) (Fin dA × Fin dB × Fin dC) ℂ) (hρ : ρ.trace = 1)
    (hdL : ∀ j, 0 < dL j) (hdR : ∀ j, 0 < dR j)
    (e : Fin dB ≃ Σ j : Fin m, Fin (dL j) × Fin (dR j))
    (L : ∀ j, Matrix (Fin dA × Fin (dL j)) (Fin dA × Fin (dL j)) ℂ)
    (R : ∀ j, Matrix (Fin (dR j) × Fin dC) (Fin (dR j) × Fin dC) ℂ)
    (hL : ∀ j, (L j).PosSemidef) (hR : ∀ j, (R j).PosSemidef)
    (heq : ∀ a a' c c' j l l' r r', ρ (a, e.symm ⟨j, (l, r)⟩, c) (a', e.symm ⟨j, (l', r')⟩, c') =
      L j (a, l) (a', l') * R j (r, c) (r', c'))
    (hne : ∀ a a' c c' j j' x x', j ≠ j' →
      ρ (a, e.symm ⟨j, x⟩, c) (a', e.symm ⟨j', x'⟩, c') = 0) :
    Nonempty (HayashiMarkovDecomposition ρ) := by
  classical
  obtain ⟨a₀, -, c₀⟩ := (Matrix.nonempty_of_trace_eq_one ρ hρ).some
  let ρL j := Matrix.normalizePosSemidef (a₀, ⟨0, hdL j⟩) (L j)
  let ρR j := Matrix.normalizePosSemidef (⟨0, hdR j⟩, c₀) (R j)
  let p j := (L j).trace.re * (R j).trace.re
  have hstate : Matrix.reindex (HayashiMarkov.abcEquiv e) (HayashiMarkov.abcEquiv e) ρ =
      HayashiMarkov.blockState dL dR p ρL ρR := by
    ext ⟨a, ⟨j, l, r⟩, c⟩ ⟨a', ⟨j', l', r'⟩, c'⟩
    have hk (j) := Matrix.kronecker_eq_trace_re_mul_normalized
      (a₀, ⟨0, hdL j⟩) (⟨0, hdR j⟩, c₀) (hL j) (hR j)
    change ρ (a, e.symm ⟨j, (l, r)⟩, c) (a', e.symm ⟨j', (l', r')⟩, c') =
      Matrix.blockDiagonal' (fun j ↦ (p j : ℂ) • (ρL j ⊗ₖ ρR j))
        ⟨j, ((a, l), (r, c))⟩ ⟨j', ((a', l'), (r', c'))⟩
    by_cases hj : j = j'
    · subst hj
      rw [heq, Matrix.blockDiagonal'_apply_eq, ← hk]
      rfl
    · rw [hne _ _ _ _ _ _ _ _ hj, Matrix.blockDiagonal'_apply_ne _ _ _ hj]
  have hdL' (j) : (ρL j).PosSemidef ∧ (ρL j).trace = 1 :=
    ⟨Matrix.normalizePosSemidef_posSemidef _ (hL j), Matrix.normalizePosSemidef_trace _ (hL j)⟩
  have hdR' (j) : (ρR j).PosSemidef ∧ (ρR j).trace = 1 :=
    ⟨Matrix.normalizePosSemidef_posSemidef _ (hR j), Matrix.normalizePosSemidef_trace _ (hR j)⟩
  refine ⟨⟨m, dL, dR, e, 1, p, fun j ↦ mul_nonneg (Complex.nonneg_iff.mp (hL j).trace_nonneg).1
    (Complex.nonneg_iff.mp (hR j).trace_nonneg).1, ?_, ρL, ρR, hdL', hdR', ?_⟩⟩
  · have htr := congrArg Matrix.trace hstate
    rw [Matrix.trace_reindex, hρ, HayashiMarkov.blockState, Matrix.trace_reindex,
      Matrix.trace_blockDiagonal'] at htr
    have hsum : (∑ j, (p j : ℂ)) = 1 := by
      rw [htr]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.trace_smul]
      change _ = _ • (ρL j ⊗ₖ ρR j).trace
      rw [Matrix.trace_kronecker, (hdL' j).2, (hdR' j).2, mul_one, smul_eq_mul, mul_one]
    exact_mod_cast hsum
  · simpa [HayashiMarkov.liftB] using hstate

/-- The entrywise product of positive semidefinite matrices is positive semidefinite. -/
private theorem posSemidef_prod_apply {ι n : Type*} [Finite n] (s : Finset ι)
    (M : ι → Matrix n n ℂ) (hM : ∀ i, (M i).PosSemidef) :
    (Matrix.of fun x y ↦ ∏ i ∈ s, M i x y).PosSemidef := by
  classical
  have := Fintype.ofFinite n
  induction s using Finset.induction_on with
  | empty =>
      convert Matrix.posSemidef_vecMulVec_self_star (fun _ : n ↦ (1 : ℂ)) using 1
      ext
      simp [Matrix.vecMulVec_apply]
  | insert i s hi ih =>
      convert (hM i).hadamard ih using 1
      ext
      simp [Finset.prod_insert hi]

end PositiveBlockProduct

section CyclicActiveMarkovDecomposition

namespace MPOTensor.PhysicalSectorFactorization

variable {d D : ℕ} {K : MPOTensor d D}

/-- The sector-coordinate periodic normalization is strictly positive at
every positive length under source zero correlation length.

Source: arXiv:1606.00608, Appendix C.2, Proposition `4to2`, lines
1614--1617. -/
theorem trace_mpo_sectorCoordinateTensor_pos_of_isSourceZCL
    (F : PhysicalSectorFactorization K)
    (hpos : ∀ q h, (F.neighboringOperator q h).PosSemidef)
    (hZCL : IsSourceZCL K) {N : ℕ} (hN : 0 < N) :
    0 < Matrix.trace (mpo F.sectorCoordinateTensor N) := by
  have : NeZero D := ⟨hZCL.bondDim_ne_zero⟩
  let : NeZero N := ⟨ne_of_gt hN⟩
  have hpsd := F.mpo_sectorCoordinateTensor_posSemidef hpos (N := N)
  have htrace : Matrix.trace (mpo F.sectorCoordinateTensor N) ≠ 0 := by
    rw [F.sectorCoordinateTensor_eq_changePhysicalBasis,
      trace_mpo_changePhysicalBasis_of_isometry F.physicalCoordinateMatrix
        F.physicalCoordinateMatrix_isometry]
    exact trace_mpo_ne_zero_of_isSourceZCL K hZCL hN
  exact hpsd.trace_pos_of_ne_zero fun hzero ↦ htrace (by simp [hzero])

section Cut

attribute [local instance] Classical.propDecidable

variable (F : PhysicalSectorFactorization K)

/-- The sector and left coordinate of a site. -/
private noncomputable def leftIndex (s : Fin (Fintype.card F.SectorSiteIndex)) :
    Σ k : Fin F.sectorCount, Fin (F.leftDim k) :=
  ⟨(F.sectorFinEquiv s).1, (F.sectorFinEquiv s).2.1⟩

/-- The sector and right coordinate of a site. -/
private noncomputable def rightIndex (s : Fin (Fintype.card F.SectorSiteIndex)) :
    Σ k : Fin F.sectorCount, Fin (F.rightDim k) :=
  ⟨(F.sectorFinEquiv s).1, (F.sectorFinEquiv s).2.2⟩

/-- The direct sum of the neighboring operators between cyclic-active sectors. -/
private noncomputable def edgeSum :
    Matrix ((Σ k : Fin F.sectorCount, Fin (F.rightDim k)) × Σ h : Fin F.sectorCount,
        Fin (F.leftDim h))
      ((Σ k : Fin F.sectorCount, Fin (F.rightDim k)) × Σ h : Fin F.sectorCount,
        Fin (F.leftDim h)) ℂ :=
  (Matrix.blockDiagonal' fun kh : Fin F.sectorCount × Fin F.sectorCount ↦
    if F.IsCyclicActiveSector kh.1 ∧ F.IsCyclicActiveSector kh.2 then
      F.neighboringOperator kh.1 kh.2 else 0).submatrix
    (fun p ↦ ⟨(p.1.1, p.2.1), (p.1.2, p.2.2)⟩) fun p ↦ ⟨(p.1.1, p.2.1), (p.1.2, p.2.2)⟩

/-- The direct sum of the left boundary factors of the separated two-step coefficient. -/
private noncomputable def leftBoundarySum (b : F.CyclicActiveSector → ℝ) :
    Matrix (Σ k : Fin F.sectorCount, Fin (F.leftDim k))
      (Σ k : Fin F.sectorCount, Fin (F.leftDim k)) ℂ :=
  Matrix.blockDiagonal' fun k ↦ if F.IsCyclicActiveSector k then
    ∑ h, (b h : ℂ) • Matrix.partialTraceLeft (F.neighboringOperator h k) else 0

/-- The direct sum of the right boundary factors of the separated two-step coefficient. -/
private noncomputable def rightBoundarySum (a : F.CyclicActiveSector → ℝ) :
    Matrix (Σ k : Fin F.sectorCount, Fin (F.rightDim k))
      (Σ k : Fin F.sectorCount, Fin (F.rightDim k)) ℂ :=
  Matrix.blockDiagonal' fun k ↦ if F.IsCyclicActiveSector k then
    ∑ q, (a q : ℂ) • Matrix.partialTraceRight (F.neighboringOperator k q) else 0

variable {F}

private theorem leftIndex_symm
    (s : Σ k : Fin F.sectorCount, Fin (F.leftDim k) × Fin (F.rightDim k)) :
    F.leftIndex (F.sectorFinEquiv.symm s) = ⟨s.1, s.2.1⟩ :=
  congrArg (fun s : Σ k : Fin F.sectorCount, Fin (F.leftDim k) × Fin (F.rightDim k) ↦
    (⟨s.1, s.2.1⟩ : Σ k : Fin F.sectorCount, Fin (F.leftDim k)))
    (F.sectorFinEquiv.apply_symm_apply s)

private theorem rightIndex_symm
    (s : Σ k : Fin F.sectorCount, Fin (F.leftDim k) × Fin (F.rightDim k)) :
    F.rightIndex (F.sectorFinEquiv.symm s) = ⟨s.1, s.2.2⟩ :=
  congrArg (fun s : Σ k : Fin F.sectorCount, Fin (F.leftDim k) × Fin (F.rightDim k) ↦
    (⟨s.1, s.2.2⟩ : Σ k : Fin F.sectorCount, Fin (F.rightDim k)))
    (F.sectorFinEquiv.apply_symm_apply s)

private theorem edgeSum_eq_zero
    {p q : (Σ k : Fin F.sectorCount, Fin (F.rightDim k)) × Σ h : Fin F.sectorCount,
      Fin (F.leftDim h)} (h : p.1.1 = q.1.1 → p.2.1 ≠ q.2.1) : F.edgeSum p q = 0 := by
  rw [edgeSum, Matrix.submatrix_apply]
  exact Matrix.blockDiagonal'_apply_ne _ _ _ fun h' ↦
    h (congrArg Prod.fst h') (congrArg Prod.snd h')

private theorem leftBoundarySum_eq_zero (b : F.CyclicActiveSector → ℝ)
    {p q : Σ k : Fin F.sectorCount, Fin (F.leftDim k)} (h : p.1 ≠ q.1) :
    F.leftBoundarySum b p q = 0 :=
  Matrix.blockDiagonal'_apply_ne _ _ _ h

private theorem rightBoundarySum_eq_zero (a : F.CyclicActiveSector → ℝ)
    {p q : Σ k : Fin F.sectorCount, Fin (F.rightDim k)} (h : p.1 ≠ q.1) :
    F.rightBoundarySum a p q = 0 :=
  Matrix.blockDiagonal'_apply_ne _ _ _ h

private theorem edgeSum_posSemidef (hpos : ∀ q h, (F.neighboringOperator q h).PosSemidef) :
    F.edgeSum.PosSemidef := by
  refine (Matrix.PosSemidef.blockDiagonal' _ fun kh ↦ ?_).submatrix _
  split_ifs
  exacts [hpos _ _, .zero]

private theorem leftBoundarySum_posSemidef
    (hpos : ∀ q h, (F.neighboringOperator q h).PosSemidef)
    {b : F.CyclicActiveSector → ℝ} (hb : ∀ h, 0 < b h) :
    (F.leftBoundarySum b).PosSemidef := by
  refine Matrix.PosSemidef.blockDiagonal' _ fun k ↦ ?_
  split_ifs
  · exact Matrix.posSemidef_sum _ fun h _ ↦
      (hpos h k).partialTraceLeft.smul (by exact_mod_cast (hb h).le)
  · exact .zero

private theorem rightBoundarySum_posSemidef
    (hpos : ∀ q h, (F.neighboringOperator q h).PosSemidef)
    {a : F.CyclicActiveSector → ℝ} (ha : ∀ q, 0 < a q) :
    (F.rightBoundarySum a).PosSemidef := by
  refine Matrix.PosSemidef.blockDiagonal' _ fun k ↦ ?_
  split_ifs
  · exact Matrix.posSemidef_sum _ fun q _ ↦
      (hpos k q).partialTraceRight.smul (by exact_mod_cast (ha q).le)
  · exact .zero

/-- The entries of the fourth-region marginal are products over the edges of the open chain and
its two ends. -/
private theorem reducedBlockState_apply_of_fourthRegion {n : ℕ} {lam : ℝ}
    {a b : F.CyclicActiveSector → ℝ}
    (hfour :
      Matrix.reindex (F.retainedOpenEdgeChainEquiv n) (F.retainedOpenEdgeChainEquiv n)
          (F.sectorCoordinateTensor.reducedBlockState (n + 2) (n + 1) (by omega)) =
        ((Matrix.trace (mpo F.sectorCoordinateTensor (n + 4)))⁻¹ : ℂ) •
          Matrix.blockDiagonal' (fun k ↦ F.cyclicActiveFourthRegionBlock lam a b k))
    (x y : Fin (n + 1) → Fin (Fintype.card F.SectorSiteIndex)) :
    F.sectorCoordinateTensor.reducedBlockState (n + 2) (n + 1) (by omega) x y =
      (Matrix.trace (mpo F.sectorCoordinateTensor (n + 4)))⁻¹ * ((lam : ℂ) ^ 2 *
        (F.leftBoundarySum b (F.leftIndex (x 0)) (F.leftIndex (y 0)) *
          (∏ i : Fin n, F.edgeSum (F.rightIndex (x i.castSucc), F.leftIndex (x i.succ))
            (F.rightIndex (y i.castSucc), F.leftIndex (y i.succ))) *
          F.rightBoundarySum a (F.rightIndex (x (Fin.last n)))
            (F.rightIndex (y (Fin.last n))))) := by
  obtain ⟨⟨k, z⟩, rfl⟩ := (F.sectorCoordinateChainEquiv (n + 1)).symm.surjective x
  obtain ⟨⟨k', z'⟩, rfl⟩ := (F.sectorCoordinateChainEquiv (n + 1)).symm.surjective y
  have h := congrFun (congrFun hfour ⟨k, F.retainedOpenEdgeEquiv k z⟩)
    ⟨k', F.retainedOpenEdgeEquiv k' z'⟩
  have hx (k) (z : F.SectorChainFiber k) : (F.retainedOpenEdgeChainEquiv n).symm
      ⟨k, F.retainedOpenEdgeEquiv k z⟩ = (F.sectorCoordinateChainEquiv (n + 1)).symm ⟨k, z⟩ := by
    rw [Equiv.symm_apply_eq]
    simp [retainedOpenEdgeChainEquiv]
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, hx, hx] at h
  rw [h, Matrix.smul_apply, smul_eq_mul]
  congr 1
  have hl (k) (z : F.SectorChainFiber k) (i : Fin (n + 1)) :
      F.leftIndex ((F.sectorCoordinateChainEquiv (n + 1)).symm ⟨k, z⟩ i) = ⟨k i, (z i).1⟩ := by
    rw [sectorCoordinateChainEquiv_symm_apply, leftIndex_symm]
  have hr (k) (z : F.SectorChainFiber k) (i : Fin (n + 1)) :
      F.rightIndex ((F.sectorCoordinateChainEquiv (n + 1)).symm ⟨k, z⟩ i) = ⟨k i, (z i).2⟩ := by
    rw [sectorCoordinateChainEquiv_symm_apply, rightIndex_symm]
  simp only [hl, hr]
  by_cases hk : k = k'
  · subst hk
    rw [Matrix.blockDiagonal'_apply_eq]
    by_cases hact : F.IsCyclicActiveRetainedWord k
    · have hact' (i) : F.IsCyclicActiveSector (k i) := hact i
      have hL (i : Fin (n + 1)) : F.leftBoundarySum b ⟨k i, (z i).1⟩ ⟨k i, (z' i).1⟩ =
          (∑ h, (b h : ℂ) • Matrix.partialTraceLeft (F.neighboringOperator h (k i)))
            (z i).1 (z' i).1 := by
        rw [leftBoundarySum, Matrix.blockDiagonal'_apply_eq, ite_eq_left (hact' i)]
      have hR (i : Fin (n + 1)) : F.rightBoundarySum a ⟨k i, (z i).2⟩ ⟨k i, (z' i).2⟩ =
          (∑ q, (a q : ℂ) • Matrix.partialTraceRight (F.neighboringOperator (k i) q))
            (z i).2 (z' i).2 := by
        rw [rightBoundarySum, Matrix.blockDiagonal'_apply_eq, ite_eq_left (hact' i)]
      have hE (i j : Fin (n + 1)) :
          F.edgeSum (⟨k i, (z i).2⟩, ⟨k j, (z j).1⟩) (⟨k i, (z' i).2⟩, ⟨k j, (z' j).1⟩) =
            F.neighboringOperator (k i) (k j) ((z i).2, (z j).1) ((z' i).2, (z' j).1) := by
        rw [edgeSum, Matrix.submatrix_apply, Matrix.blockDiagonal'_apply_eq (k := (k i, k j)),
          ite_eq_left ⟨hact' i, hact' j⟩]
      let E (i j : Fin (n + 1)) := F.edgeSum (⟨k i, (z i).2⟩, ⟨k j, (z j).1⟩)
        (⟨k i, (z' i).2⟩, ⟨k j, (z' j).1⟩)
      let Lb (i : Fin (n + 1)) := F.leftBoundarySum b ⟨k i, (z i).1⟩ ⟨k i, (z' i).1⟩
      let Rb (i : Fin (n + 1)) := F.rightBoundarySum a ⟨k i, (z i).2⟩ ⟨k i, (z' i).2⟩
      have hentry : F.cyclicActiveFourthRegionBlock lam a b k
          (F.retainedOpenEdgeEquiv k z) (F.retainedOpenEdgeEquiv k z') =
          (lam : ℂ) ^ 2 * ((∏ i : Fin n,
            E ((Fin.last n).succAbove i) ((Fin.last n).succAbove i + 1)) *
              (Rb (Fin.last n) * Lb (Fin.last n + 1))) := by
        simp only [E, Lb, Rb, hE, hL, hR]
        have hblock : F.cyclicActiveFourthRegionBlock lam a b k = (lam : ℂ) ^ 2 •
            (F.retainedBulkProduct k ⊗ₖ F.cyclicActiveSeparatedBoundary a b
              (F.cyclicActiveRetainedWord hact (Fin.last n + 1))
              (F.cyclicActiveRetainedWord hact (Fin.last n))) := by
          unfold cyclicActiveFourthRegionBlock
          exact dite_eq_left hact
        rw [hblock]
        have hzin (z : F.SectorChainFiber k) (i : Fin n) : (F.retainedOpenEdgeEquiv k z).1 i =
            ((z ((Fin.last n).succAbove i)).2, (z ((Fin.last n).succAbove i + 1)).1) := by
          simpa using (F.retainedOpenEdgeEquiv_symm_internal_edge k
            (F.retainedOpenEdgeEquiv k z) i).symm
        have hzlast (z : F.SectorChainFiber k) : (F.retainedOpenEdgeEquiv k z).2 =
            ((z (Fin.last n)).2, (z (Fin.last n + 1)).1) := by
          simpa using (F.cyclicEdgeEquiv_retainedOpenEdgeEquiv_symm_last k
            (F.retainedOpenEdgeEquiv k z)).symm
        change (lam : ℂ) ^ 2 * (F.retainedBulkProduct k (F.retainedOpenEdgeEquiv k z).1
            (F.retainedOpenEdgeEquiv k z').1 *
          F.cyclicActiveSeparatedBoundary a b (F.cyclicActiveRetainedWord hact (Fin.last n + 1))
            (F.cyclicActiveRetainedWord hact (Fin.last n)) (F.retainedOpenEdgeEquiv k z).2
            (F.retainedOpenEdgeEquiv k z').2) = _
        rw [hzlast, hzlast, retainedBulkProduct]
        simp only [hzin]
        rfl
      rw [hentry]
      simp only [Fin.succAbove_last, Fin.coeSucc_eq_succ, Fin.last_add_one]
      change _ = (lam : ℂ) ^ 2 * (Lb 0 * (∏ i : Fin n, E i.castSucc i.succ) * Rb (Fin.last n))
      ring
    · obtain ⟨i, hi⟩ := not_forall.mp hact
      have hzero : F.cyclicActiveFourthRegionBlock lam a b k = 0 := by
        simp [cyclicActiveFourthRegionBlock, hact]
      rw [hzero, Matrix.zero_apply]
      symm
      refine mul_eq_zero_of_right _ (mul_eq_zero_of_left ?_ _)
      cases i using Fin.cases with
      | zero =>
          refine mul_eq_zero_of_left ?_ _
          rw [leftBoundarySum, Matrix.blockDiagonal'_apply_eq, ite_eq_right hi, Matrix.zero_apply]
      | succ i =>
          refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ i) ?_)
          rw [edgeSum, Matrix.submatrix_apply,
            Matrix.blockDiagonal'_apply_eq (k := (k i.castSucc, k i.succ)),
            ite_eq_right fun h ↦ hi h.2, Matrix.zero_apply]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hk
    rw [Matrix.blockDiagonal'_apply_ne _ _ _ hk]
    symm
    refine mul_eq_zero_of_right _ (mul_eq_zero_of_left ?_ _)
    cases i using Fin.cases with
    | zero => exact mul_eq_zero_of_left (leftBoundarySum_eq_zero b hi) _
    | succ i =>
        exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ i)
          (edgeSum_eq_zero fun _ ↦ hi))

variable (F)

/-- The factor of the open chain to the left of a site, including the left coordinate of that
site. -/
private noncomputable def leftChainFactor (A : ℕ) (b : F.CyclicActiveSector → ℝ) :
    Matrix ((Fin (A + 1) → Σ k : Fin F.sectorCount, Fin (F.leftDim k)) ×
        (Fin A → Σ k : Fin F.sectorCount, Fin (F.rightDim k)))
      ((Fin (A + 1) → Σ k : Fin F.sectorCount, Fin (F.leftDim k)) ×
        (Fin A → Σ k : Fin F.sectorCount, Fin (F.rightDim k))) ℂ :=
  (F.leftBoundarySum b).submatrix (fun u ↦ u.1 0) (fun u ↦ u.1 0) ⊙
    Matrix.of fun u v ↦ ∏ i : Fin A,
      F.edgeSum.submatrix (fun u ↦ (u.2 i, u.1 i.succ)) (fun u ↦ (u.2 i, u.1 i.succ)) u v

/-- The factor of the open chain to the right of a site, including the right coordinate of that
site. -/
private noncomputable def rightChainFactor (C : ℕ) (a : F.CyclicActiveSector → ℝ) :
    Matrix ((Fin (C + 1) → Σ k : Fin F.sectorCount, Fin (F.rightDim k)) ×
        (Fin C → Σ k : Fin F.sectorCount, Fin (F.leftDim k)))
      ((Fin (C + 1) → Σ k : Fin F.sectorCount, Fin (F.rightDim k)) ×
        (Fin C → Σ k : Fin F.sectorCount, Fin (F.leftDim k))) ℂ :=
  (Matrix.of fun u v ↦ ∏ i : Fin C,
      F.edgeSum.submatrix (fun u ↦ (u.1 i.castSucc, u.2 i)) (fun u ↦ (u.1 i.castSucc, u.2 i)) u v) ⊙
    (F.rightBoundarySum a).submatrix (fun u ↦ u.1 (Fin.last C)) (fun u ↦ u.1 (Fin.last C))

variable {F}

private theorem rightChainFactor_eq_zero {C : ℕ} (a : F.CyclicActiveSector → ℝ)
    {u v : (Fin (C + 1) → Σ k : Fin F.sectorCount, Fin (F.rightDim k)) ×
      (Fin C → Σ k : Fin F.sectorCount, Fin (F.leftDim k))}
    (h : (u.1 0).1 ≠ (v.1 0).1) : F.rightChainFactor C a u v = 0 := by
  cases C with
  | zero => exact mul_eq_zero_of_right _ (rightBoundarySum_eq_zero a h)
  | succ C =>
      refine mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ (0 : Fin (C + 1))) ?_) _
      exact edgeSum_eq_zero fun h' ↦ (h h').elim

end Cut

/-- Assemble a Hayashi decomposition from an explicit positive factorization
of the normalized two-step cyclic-active coefficient and the corresponding
fourth-region formula.

The entries of the marginal are products over the edges of the open chain, so those of a block at
the middle site are a product of a left and a right factor. Both are positive by the Schur product
theorem.

Source: arXiv:1606.00608, Appendix C.2, Proposition `4to2`, lines
1606--1617. -/
theorem exists_hayashiMarkovDecomposition_cyclicActiveCut_of_fourthRegion
    (F : PhysicalSectorFactorization K)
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
  intro ρ_ABC
  let σ := tripartiteSplitEquiv (Fintype.card F.SectorSiteIndex) A 1 C
  let c : ℂ := (Matrix.trace (mpo F.sectorCoordinateTensor (A + C + 4)))⁻¹ * (lam : ℂ) ^ 2
  have hc : 0 ≤ c := by
    refine mul_nonneg (inv_nonneg.mpr htC.le) ?_
    exact_mod_cast sq_nonneg lam
  let e : Fin (Fintype.card F.SectorSiteIndex ^ 1) ≃
      Σ j : Fin F.sectorCount, Fin (F.leftDim j) × Fin (F.rightDim j) :=
    (finFunctionFinEquiv.symm.trans (Equiv.funUnique (Fin 1) _)).trans F.sectorFinEquiv
  let uL (p : Fin (Fintype.card F.SectorSiteIndex ^ A))
      (s : Σ k : Fin F.sectorCount, Fin (F.leftDim k)) :
      (Fin (A + 1) → Σ k : Fin F.sectorCount, Fin (F.leftDim k)) ×
        (Fin A → Σ k : Fin F.sectorCount, Fin (F.rightDim k)) :=
    (Fin.snoc (α := fun _ ↦ Σ k : Fin F.sectorCount, Fin (F.leftDim k))
      (fun i ↦ F.leftIndex (finFunctionFinEquiv.symm p i)) s,
      fun i ↦ F.rightIndex (finFunctionFinEquiv.symm p i))
  let uR (s : Σ k : Fin F.sectorCount, Fin (F.rightDim k))
      (q : Fin (Fintype.card F.SectorSiteIndex ^ C)) :
      (Fin (C + 1) → Σ k : Fin F.sectorCount, Fin (F.rightDim k)) ×
        (Fin C → Σ k : Fin F.sectorCount, Fin (F.leftDim k)) :=
    (Fin.cons (α := fun _ ↦ Σ k : Fin F.sectorCount, Fin (F.rightDim k)) s
      (fun i ↦ F.rightIndex (finFunctionFinEquiv.symm q i)),
      fun i ↦ F.leftIndex (finFunctionFinEquiv.symm q i))
  have hentry (p p' q q' s s') : ρ_ABC (p, e.symm s, q) (p', e.symm s', q') =
      c * F.leftChainFactor A b (uL p ⟨s.1, s.2.1⟩) (uL p' ⟨s'.1, s'.2.1⟩) *
        F.rightChainFactor C a (uR ⟨s.1, s.2.2⟩ q) (uR ⟨s'.1, s'.2.2⟩ q') := by
    let x (p q) (s : Σ j : Fin F.sectorCount, Fin (F.leftDim j) × Fin (F.rightDim j)) :
        Fin (A + C + 1) → Fin (Fintype.card F.SectorSiteIndex) :=
      σ.symm (p, e.symm s, q) ∘ Fin.cast (by omega)
    have hxA (p q s) (i : Fin A) : x p q s ⟨i, by omega⟩ = finFunctionFinEquiv.symm p i := by
      have : Fin.cast (show A + C + 1 = A + 1 + C by omega) ⟨i, by omega⟩ =
        Fin.castAdd C (Fin.castAdd 1 i) := rfl
      simp only [x, Function.comp_apply, this]
      simp [σ, tripartiteSplitEquiv, MPOTensor.blockSplitEquiv,
        finSumFinEquiv_symm_apply_castAdd, Equiv.sumArrowEquivProdArrow_symm_apply_inl]
    have hxB (p q s) : x p q s ⟨A, by omega⟩ = F.sectorFinEquiv.symm s := by
      have : Fin.cast (show A + C + 1 = A + 1 + C by omega) ⟨A, by omega⟩ =
        Fin.castAdd C (Fin.natAdd A 0) := rfl
      simp only [x, Function.comp_apply, this]
      simp [σ, e, tripartiteSplitEquiv, MPOTensor.blockSplitEquiv,
        finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd,
        Equiv.sumArrowEquivProdArrow_symm_apply_inl, Equiv.sumArrowEquivProdArrow_symm_apply_inr]
    have hxC (p q s) (i : Fin C) :
        x p q s ⟨A + (i + 1), by omega⟩ = finFunctionFinEquiv.symm q i := by
      have : Fin.cast (show A + C + 1 = A + 1 + C by omega) ⟨A + (i + 1), by omega⟩ =
          Fin.natAdd (A + 1) i := by
        ext
        simp
        omega
      simp only [x, Function.comp_apply, this]
      simp [σ, tripartiteSplitEquiv, MPOTensor.blockSplitEquiv,
        finSumFinEquiv_symm_apply_natAdd, Equiv.sumArrowEquivProdArrow_symm_apply_inr]
    have hleft (p q s) (i : Fin (A + 1)) :
        F.leftIndex (x p q s ⟨i, by omega⟩) = (uL p ⟨s.1, s.2.1⟩).1 i := by
      cases i using Fin.lastCases with
      | last => exact (congrArg F.leftIndex (hxB p q s)).trans (by simp [uL, leftIndex_symm])
      | cast i => simpa [uL] using congrArg F.leftIndex (hxA p q s i)
    have hright (p q s) (i : Fin (C + 1)) :
        F.rightIndex (x p q s ⟨A + i, by omega⟩) = (uR ⟨s.1, s.2.2⟩ q).1 i := by
      cases i using Fin.cases with
      | zero => exact (congrArg F.rightIndex (hxB p q s)).trans (by simp [uR, rightIndex_symm])
      | succ i => simpa [uR] using congrArg F.rightIndex (hxC p q s i)
    have hcast := reducedBlockState_cast F.sectorCoordinateTensor
      (N := A + C + 2) (k := A + C + 1) (k' := A + 1 + C)
      (h := show A + 1 + C = A + C + 1 by omega) (hk := by omega) (x p q s) (x p' q' s')
    refine (hcast.symm.trans (F.reducedBlockState_apply_of_fourthRegion hfour _ _)).trans ?_
    rw [Fin.prod_univ_add]
    have h0 (p q s) : F.leftIndex (x p q s 0) = (uL p ⟨s.1, s.2.1⟩).1 0 := hleft p q s 0
    have hlast (p q s) : F.rightIndex (x p q s (Fin.last (A + C))) =
        (uR ⟨s.1, s.2.2⟩ q).1 (Fin.last C) := hright p q s (Fin.last C)
    have h1 (p q s) (i : Fin A) : F.rightIndex (x p q s (Fin.castAdd C i).castSucc) =
        (uL p ⟨s.1, s.2.1⟩).2 i := congrArg F.rightIndex (hxA p q s i)
    have h2 (p q s) (i : Fin A) : F.leftIndex (x p q s (Fin.castAdd C i).succ) =
        (uL p ⟨s.1, s.2.1⟩).1 i.succ := hleft p q s i.succ
    have h3 (p q s) (i : Fin C) : F.rightIndex (x p q s (Fin.natAdd A i).castSucc) =
        (uR ⟨s.1, s.2.2⟩ q).1 i.castSucc := hright p q s i.castSucc
    have h4 (p q s) (i : Fin C) : F.leftIndex (x p q s (Fin.natAdd A i).succ) =
        (uR ⟨s.1, s.2.2⟩ q).2 i := congrArg F.leftIndex (hxC p q s i)
    simp only [h0, hlast, h1, h2, h3, h4, leftChainFactor, rightChainFactor,
      Matrix.hadamard_apply, Matrix.submatrix_apply, Matrix.of_apply, c]
    ring
  refine nonempty_hayashiMarkovDecomposition_of_blocks ρ_ABC ?_ F.leftDim_pos F.rightDim_pos e
    (fun j ↦ (c • F.leftChainFactor A b).submatrix (fun u ↦ uL u.1 ⟨j, u.2⟩)
      fun u ↦ uL u.1 ⟨j, u.2⟩)
    (fun j ↦ (F.rightChainFactor C a).submatrix (fun u ↦ uR ⟨j, u.1⟩ u.2)
      fun u ↦ uR ⟨j, u.1⟩ u.2) (fun j ↦ ?_) (fun j ↦ ?_) ?_ ?_
  · exact (Matrix.trace_reindex σ _).trans
      (MPOTensor.reducedBlockState_trace F.sectorCoordinateTensor
        (A + C + 2) (A + 1 + C) (by omega) htraceShort)
  · exact ((((leftBoundarySum_posSemidef hpos hb).submatrix _).hadamard
      (posSemidef_prod_apply _ _ fun i ↦ (edgeSum_posSemidef hpos).submatrix _)).smul
        hc).submatrix _
  · exact ((posSemidef_prod_apply _ _ fun i ↦ (edgeSum_posSemidef hpos).submatrix _).hadamard
      ((rightBoundarySum_posSemidef hpos ha).submatrix _)).submatrix _
  · intro p p' q q' j l l' r r'
    exact hentry _ _ _ _ _ _
  · intro p p' q q' j j' x x' hj
    rw [hentry, rightChainFactor_eq_zero a (by simpa [uR] using hj), mul_zero]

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
