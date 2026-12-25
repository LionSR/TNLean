/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.MPDO.CommutingForm.EtaEdgeSplitting
public import TNLean.MPS.FundamentalTheorem.PhysicalSupport.GSNNCHOrthogonalSectors
public import TNLean.MPS.Operator.PhysicalSector.PhysicalSectorCoordinateTransport
import TNLean.MPS.Operator.PhysicalSector.SitewisePhysicalMatrix
public import TNLean.MPS.Operator.PhysicalSector.SectorBondInteraction
import TNLean.MPS.Operator.PhysicalSector.CommutingBondEtaCyclicCore
import QICLean.Analysis.FunctionalCalculus.MatrixSqrt

/-!
# Commuting bonds matched to jointly spanning tensors

Let the length-four chain operators of tensors `A s` with joint one-letter span sum, with nonzero
coefficients, to the length-four chain operator of cyclic edge weights with positive matrices
`η q h`. Then the projections onto the sectors that are active in the different `A s` are pairwise
orthogonal and cut out the summands (`MPOTensor.FourCycle.isMPDO_block`), and each `A s` generates
products of one supported commuting bond at every length
(`MPOTensor.FourCycle.nonempty_family_of_closes`).

Source: arXiv:1606.00608, Definition 4.8, lines 838--850, and Appendix C.2, Proposition
`prop4to2`, lines 1801--1808.
-/

@[expose] public section

open scoped Matrix BigOperators ComplexOrder Kronecker
open MPOTensor.PhysicalSectorFactorization

namespace MPOTensor.FourCycle

variable {d K g : ℕ} {dim : Fin g → ℕ}

section
variable (dl dr : Fin K → ℕ) (e : Matrix.EtaSiteIndex K dl dr ≃ Fin d)
  (η : (q h : Fin K) → Matrix (Matrix.EtaEdgeIndex dl dr q h) (Matrix.EtaEdgeIndex dl dr q h) ℂ)

/-- A sector bond with positive edge matrices is positive. -/
theorem sectorBondInteraction_posSemidef (hη : ∀ q h, (η q h).PosSemidef) :
    (MPSTensor.sectorBondInteraction dl dr e η).PosSemidef := by
  have h (qh : Fin K × Fin K) : (((1 : Matrix (Fin (dl qh.1)) (Fin (dl qh.1)) ℂ) ⊗ₖ
      η qh.1 qh.2) ⊗ₖ (1 : Matrix (Fin (dr qh.2)) (Fin (dr qh.2)) ℂ)).PosSemidef :=
    (Matrix.PosSemidef.one.kronecker (hη _ _)).kronecker Matrix.PosSemidef.one
  exact ((Matrix.PosSemidef.blockDiagonal' _ h).submatrix _).submatrix _

/-- An entry of a sector bond vanishes unless ket and bra have the same sectors and the edge matrix
of these sectors is nonzero. -/
theorem sectorBondInteraction_apply_eq_zero {σ τ : Fin 2 → Fin d}
    (h : siteLabel e (σ 0) ≠ siteLabel e (τ 0) ∨ siteLabel e (σ 1) ≠ siteLabel e (τ 1) ∨
      η (siteLabel e (σ 0)) (siteLabel e (σ 1)) = 0) :
    MPSTensor.sectorBondInteraction dl dr e η σ τ = 0 := by
  rw [MPSTensor.sectorBondInteraction, Matrix.reindex_apply, Matrix.submatrix_apply,
    Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.blockDiagonal'_apply]
  split_ifs with h'
  · have h1 : siteLabel e (σ 0) = siteLabel e (τ 0) := congrArg Prod.fst h'
    have h2 : siteLabel e (σ 1) = siteLabel e (τ 1) := congrArg Prod.snd h'
    have h3 := (h.resolve_left (not_not_intro h1)).resolve_left (not_not_intro h2)
    have h4 : η (((Matrix.etaPairSpatialBlockEquiv e).symm (finTwoArrowEquiv (Fin d) σ)).1).1
        (((Matrix.etaPairSpatialBlockEquiv e).symm (finTwoArrowEquiv (Fin d) σ)).1).2 = 0 := h3
    simp [h4]
  · rfl

/-- The commuting bond with given positive edge matrices.

Source: arXiv:1606.00608, Appendix C.2, equation `expression`, lines 1569--1594. -/
noncomputable def etaCommutingBond (hη : ∀ q h, (η q h).PosSemidef) : CommutingBond d where
  bond := MPSTensor.sectorBondInteraction dl dr e η
  bond_pos := sectorBondInteraction_posSemidef dl dr e η hη
  bond_comm hN i j := (MPSTensor.sectorBondInteraction_translate_commute dl dr e η hN i j).eq

/-- The product of the translates of a sector bond is the chain operator of its cyclic edge
weights. -/
theorem etaCommutingBond_product (hη : ∀ q h, (η q h).PosSemidef) {N : ℕ} (hN : 2 ≤ N) :
    (etaCommutingBond dl dr e η hη).product hN =
      mpo (cyclicEdgeWeightTensor (etaCyclicEdgeWeight dl dr e η)) N := by
  have : NeZero N := ⟨by omega⟩
  apply (Matrix.reindex (Matrix.etaCyclicEdgeEquiv dl dr e)
    (Matrix.etaCyclicEdgeEquiv dl dr e)).injective
  rw [reindex_mpo_cyclicEdgeWeightTensor_etaCyclicEdgeWeight]
  exact reindex_product_placeAlong_ringWindow_of_etaPair_decomposition hN dl dr e η _
    (MPSTensor.reindex_sectorBondInteraction dl dr e η)
end

section
variable (dl dr : Fin K → ℕ) (e : Matrix.EtaSiteIndex K dl dr ≃ Fin d)
  (η : (q h : Fin K) → Matrix (Matrix.EtaEdgeIndex dl dr q h) (Matrix.EtaEdgeIndex dl dr q h) ℂ)
  (A : (s : Fin g) → MPOTensor d (dim s))

open Classical in
/-- The projection onto the basis vectors whose sector is active in the tensor `A s`. -/
noncomputable def activeProjection (s : Fin g) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.diagonal fun i ↦ if Active (etaSplitting dl dr e η) A s (siteLabel e i) then 1 else 0

theorem activeProjection_isOrthogonal (s : Fin g) :
    IsOrthogonalProjection (activeProjection dl dr e η A s) := by
  classical
  constructor
  · rw [activeProjection, Matrix.IsHermitian, Matrix.diagonal_conjTranspose]
    congr 1
    funext i
    simp only [Pi.star_apply]
    split_ifs <;> simp
  · rw [activeProjection, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    split_ifs <;> simp

variable {A} {m : Fin g → ℂ}

/-- The projections of different tensors are orthogonal. -/
theorem activeProjection_mul_of_ne (hm : ∀ s, m s ≠ 0)
    (hE : (etaSplitting dl dr e η).Closes m A)
    (hA : MPSTensor.WordTupleSpanTop A 1) {s t : Fin g} (hst : s ≠ t) :
    activeProjection dl dr e η A s * activeProjection dl dr e η A t = 0 := by
  classical
  rw [activeProjection, activeProjection, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_zero]
  congr 1
  funext i
  by_cases h : Active (etaSplitting dl dr e η) A s (siteLabel e i)
  · simp [not_active_of_ne _ hm hE hA hst h]
  · simp [h]

private theorem activeProjection_mul_mul_apply (Y : Matrix (Fin d) (Fin d) ℂ) (s : Fin g)
    (i j : Fin d) :
    (activeProjection dl dr e η A s * Y * (activeProjection dl dr e η A s)ᴴ) i j =
      open Classical in
      if Active (etaSplitting dl dr e η) A s (siteLabel e i) ∧
        Active (etaSplitting dl dr e η) A s (siteLabel e j) then Y i j else 0 := by
  classical
  rw [(activeProjection_isOrthogonal dl dr e η A s).1.eq, activeProjection,
    Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases h1 : Active (etaSplitting dl dr e η) A s (siteLabel e i) <;>
  by_cases h2 : Active (etaSplitting dl dr e η) A s (siteLabel e j) <;> simp [h1, h2]

private theorem lab_of_ne_zero (hm : ∀ s, m s ≠ 0)
    (hE : (etaSplitting dl dr e η).Closes m A)
    (hA : MPSTensor.WordTupleSpanTop A 1) {s : Fin g} {i j : Fin d}
    (h : A s (i, j) ≠ 0) : siteLabel e i = siteLabel e j ∧
      Active (etaSplitting dl dr e η) A s (siteLabel e i) := by
  have h1 : siteLabel e i = siteLabel e j := by
    by_contra hne
    exact h (eq_zero_of_lab_none _ hm hE hA s (by simp [etaSplitting, hne]))
  exact ⟨h1, (i, j), by simp [etaSplitting, h1], h⟩

/-- The projection of `A s` fixes `A s` and annihilates the other tensors. -/
theorem changePhysicalBasis_activeProjection (hm : ∀ s, m s ≠ 0)
    (hE : (etaSplitting dl dr e η).Closes m A) (hA : MPSTensor.WordTupleSpanTop A 1) (s t : Fin g) :
    changePhysicalBasis (activeProjection dl dr e η A s) (A t) = if t = s then A t else 0 := by
  classical
  funext ⟨i, j⟩
  ext p q
  change (activeProjection dl dr e η A s * physicalSlice (A t) p q *
    (activeProjection dl dr e η A s)ᴴ) i j = _
  rw [activeProjection_mul_mul_apply]
  by_cases h0 : A t (i, j) = 0
  · have : physicalSlice (A t) p q i j = 0 := congrFun (congrFun h0 p) q
    rw [this]
    split_ifs <;> simp [h0]
  · obtain ⟨h1, h2⟩ := lab_of_ne_zero dl dr e η hm hE hA h0
    by_cases hts : t = s
    · subst hts
      rw [ite_eq_left ⟨h2, h1 ▸ h2⟩, ite_eq_left rfl]
      rfl
    · rw [ite_eq_right fun h ↦ not_active_of_ne _ hm hE hA hts h2 h.1, ite_eq_right hts]
      rfl

private theorem mpo_zero {D N : ℕ} (hN : 0 < N) : mpo (0 : MPOTensor d D) N = 0 := by
  have : NeZero N := ⟨hN.ne'⟩
  ext σ τ
  rw [mpo_apply_of_vecMulVec _ (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ by simp)]
  simpa using hN.ne'

/-- If the sum of the chain operators with positive multiplicities is positive semidefinite, so is
every summand, at every positive length. -/
theorem isMPDO_block {m : Fin g → ℕ} (hm : ∀ s, 0 < m s)
    (hE : (etaSplitting dl dr e η).Closes (fun s ↦ (m s : ℂ)) A)
    (hA : MPSTensor.WordTupleSpanTop A 1)
    (hpos : ∀ N : ℕ, 0 < N → (∑ s, (m s : ℂ) • mpo (A s) N).PosSemidef) (s : Fin g) :
    IsMPDO (A s) := by
  classical
  intro N hN
  have hm' : ∀ s, (m s : ℂ) ≠ 0 := fun s ↦ Nat.cast_ne_zero.mpr (hm s).ne'
  let Q := Matrix.piKronecker fun _ : Fin N ↦ activeProjection dl dr e η A s
  have h1 : singleKrausMap Q (∑ t, (m t : ℂ) • mpo (A t) N) = (m s : ℂ) • mpo (A s) N := by
    simp only [map_sum, map_smul, Q, singleKrausMap_piKronecker_mpo,
      changePhysicalBasis_activeProjection dl dr e η hm' hE hA]
    rw [Finset.sum_eq_single s (fun t _ hts ↦ by simp [hts, mpo_zero hN]) (by simp)]
    simp
  have h2 : (singleKrausMap Q (∑ t, (m t : ℂ) • mpo (A t) N)).PosSemidef := by
    rw [singleKrausMap_apply]
    exact (hpos N hN).mul_mul_conjTranspose_same Q
  rw [h1] at h2
  have h3 := h2.smul (a := (m s : ℂ)⁻¹) (inv_nonneg.mpr (Nat.cast_nonneg _))
  rwa [smul_smul, inv_mul_cancel₀ (hm' s), one_smul] at h3

/-- **Matched commuting bonds.** Jointly spanning tensors that generate matrix product density
operators and whose length-four closures sum to products of cyclic edge weights form an
orthogonally supported family of commuting-bond products, at every length `N ≥ 2`. -/
theorem nonempty_family_of_closes (hη : ∀ q h, (η q h).PosSemidef) (hm : ∀ s, m s ≠ 0)
    (hE : (etaSplitting dl dr e η).Closes m A)
    (hA : MPSTensor.WordTupleSpanTop A 1) (hMPDO : ∀ s, IsMPDO (A s)) :
    Nonempty (OrthogonalCommutingSectorFamily A) := by
  classical
  obtain ⟨L, R, t, hLR, ht0, hnone, -, hdot⟩ := exists_edge_factorization _ hm hE hA
  have hdot' (s : Fin g) (a b : Fin d × Fin d) : R s a ⬝ᵥ L s b =
      t s (siteLabel e a.1) (siteLabel e b.1) * etaCyclicEdgeWeight dl dr e η a.1 a.2 b.1 b.2 := by
    by_cases ha : siteLabel e a.1 = siteLabel e a.2
    · by_cases hb : siteLabel e b.1 = siteLabel e b.2
      · exact hdot s a b _ _ (by simp [etaSplitting, ha]) (by simp [etaSplitting, hb])
      · rw [(hnone s b (by simp [etaSplitting, hb])).1,
          etaCyclicEdgeWeight_eq_zero dl dr e η (by simp [hb])]
        simp
    · rw [(hnone s a (by simp [etaSplitting, ha])).2,
        etaCyclicEdgeWeight_eq_zero dl dr e η (by simp [ha])]
      simp
  let η' (s : Fin g) (q h : Fin K) := ((‖t s q h‖ : ℝ) : ℂ) • η q h
  have hη' (s : Fin g) (q h : Fin K) : (η' s q h).PosSemidef :=
    (hη q h).smul (by exact_mod_cast norm_nonneg _)
  refine ⟨{
    projection := activeProjection dl dr e η A
    projection_isOrthogonal := activeProjection_isOrthogonal dl dr e η A
    projection_orthogonal := activeProjection_mul_of_ne dl dr e η hm hE hA
    bondData := fun s ↦ etaCommutingBond dl dr e (η' s) (hη' s)
    bond_supported := fun s ↦ ?_
    realizes_mpo := fun s N hN ↦ ⟨1, one_pos, ?_⟩ }⟩
  · have hdiag : twoSiteSectorProjection (activeProjection dl dr e η A s) =
        Matrix.diagonal fun σ : Fin 2 → Fin d ↦
          if Active (etaSplitting dl dr e η) A s (siteLabel e (σ 0)) ∧
            Active (etaSplitting dl dr e η) A s (siteLabel e (σ 1)) then (1 : ℂ) else 0 := by
      rw [twoSiteSectorProjection, activeProjection, Matrix.diagonal_kronecker_diagonal,
        Matrix.reindex_apply, Matrix.submatrix_diagonal_equiv]
      congr 1
      funext σ
      by_cases h1 : Active (etaSplitting dl dr e η) A s (siteLabel e (σ 0)) <;>
      by_cases h2 : Active (etaSplitting dl dr e η) A s (siteLabel e (σ 1)) <;>
        simp [h1, h2, finTwoArrowEquiv]
    rw [hdiag]
    ext σ τ
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases h0 : (etaCommutingBond dl dr e (η' s) (hη' s)).bond σ τ = 0
    · simp [h0]
    · have h1 : ¬ _ := mt (sectorBondInteraction_apply_eq_zero dl dr e (η' s) (σ := σ) (τ := τ)) h0
      push Not at h1
      obtain ⟨h1, h2, h3⟩ := h1
      have h4 : t s (siteLabel e (σ 0)) (siteLabel e (σ 1)) ≠ 0 := fun h ↦ h3 (by simp [η', h])
      have h5 := mt (ht0 s _ _) h4
      push Not at h5
      rw [← h1, ← h2, ite_eq_left h5, one_mul, mul_one]
  · have : NeZero N := ⟨by omega⟩
    rw [Complex.ofReal_one, one_smul, etaCommutingBond_product]
    refine mpo_eq_norm_smul dl dr e η hη (t s) (A s) (fun σ τ ↦ ?_) (hMPDO s N (by omega))
    rw [mpo_apply_of_vecMulVec _ _ _ (hLR s)]
    exact Finset.prod_congr rfl fun n _ ↦ hdot' s _ _

/-- The four-letter identity is the equality of the length-four chain operators. -/
theorem closes_of_four
    (h : ∑ s, m s • mpo (A s) 4 =
      mpo (cyclicEdgeWeightTensor (etaCyclicEdgeWeight dl dr e η)) 4) :
    (etaSplitting dl dr e η).Closes m A := by
  intro a b c f
  have h' := congrFun (congrFun h ![a.1, b.1, c.1, f.1]) ![a.2, b.2, c.2, f.2]
  rw [mpo_cyclicEdgeWeightTensor, Fin.prod_univ_four, Matrix.sum_apply] at h'
  simpa [mpo_apply, mpoMatrixEntry, List.ofFn_succ, Matrix.mul_assoc, etaSplitting] using h'

end

end MPOTensor.FourCycle
