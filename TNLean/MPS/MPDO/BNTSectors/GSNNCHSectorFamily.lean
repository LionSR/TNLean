/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.FundamentalTheorem.PhysicalSupport.GSNNCHOrthogonalSectors
public import TNLean.MPS.Operator.PhysicalSector.PhysicalSectorCoordinateTransport
public import TNLean.MPS.Tensor.Gauge.WordTupleGauge
import TNLean.MPS.MPDO.CommutingForm.GSNNCHFourSiteBond
import TNLean.MPS.MPDO.CommutingForm.EtaSectorFamily
import TNLean.MPS.Tensor.Gauge.JointOneSiteSpan
import TNLean.MPS.Operator.PhysicalSector.CommutingBondEtaDecomposition
import TNLean.MPS.Operator.PhysicalSector.SitewisePhysicalMatrix
import TNLean.MPS.FundamentalTheorem.PhysicalSupport.PhysicalSupportProductTransport
import QICLean.Algebra.Kronecker.PiKroneckerProducts
import QICLean.Channel.KrausMap.SingleKrausMap
import QICLean.Channel.KrausMap.SingleKrausPositivity

/-!
# The GSNNCH form gives commuting bonds matched to the canonical blocks

Definition 4.8 of arXiv:1606.00608, lines 838--850, expresses the operators of a tensor through
orthogonal sectors that need not be the blocks of its canonical form, and it lets the sectors and
bonds depend on the chain length. For a tensor whose blocks have joint one-letter span, the form at
length four already determines, for every block, a supported commuting bond that realizes its
operators at every length `N ≥ 2`; these bonds have pairwise orthogonal one-site supports. The
blocks also generate matrix product density operators, including at length one
(`MPOTensor.isMPDO_and_nonempty_orthogonalCommutingSectorFamily`).

Source: arXiv:1606.00608, Appendix C.2, Proposition `prop4to2`, lines 1801--1808. The proof there
applies Proposition `4to2` to "each of the terms in the direct sum", which presupposes this
matching.
-/

@[expose] public section

open scoped Matrix BigOperators ComplexOrder Kronecker
open ManyBody MPOTensor.PhysicalSectorFactorization

namespace MPOTensor

variable {d D g : ℕ} {dim : Fin g → ℕ}

section Unitary
variable (U : Matrix (Fin d) (Fin d) ℂ)

/-- Conjugating a placed bond by a sitewise unitary places the conjugated bond. -/
theorem singleKrausMap_placeAlong_ringWindow_of_unitary (hU : Uᴴ * U = 1) (hU' : U * Uᴴ = 1)
    {N : ℕ} (hN : 2 ≤ N) (i : Fin N) (B : Matrix (Fin 2 → Fin d) (Fin 2 → Fin d) ℂ) :
    singleKrausMap (Matrix.piKronecker fun _ : Fin N ↦ U)
        (placeAlong (X := fun _ ↦ Fin d) (ringWindow hN i) B) =
      placeAlong (X := fun _ ↦ Fin d) (ringWindow hN i)
        (singleKrausMap (Matrix.piKronecker fun _ : Fin 2 ↦ U) B) := by
  rw [singleKrausMap_placeAlong_ringWindow_eq_range_mul_lift U hU hN i B]
  simp only [singleKrausMap_apply, Matrix.mul_one]
  rw [Matrix.piKronecker_const_mul_conjTranspose, hU', Matrix.piKronecker_one, Matrix.one_mul]

/-- A commuting bond conjugated by a sitewise unitary. -/
noncomputable def CommutingBond.conj (hU : Uᴴ * U = 1) (hU' : U * Uᴴ = 1) (B : CommutingBond d) :
    CommutingBond d where
  bond := singleKrausMap (Matrix.piKronecker fun _ : Fin 2 ↦ U) B.bond
  bond_pos := by
    rw [singleKrausMap_apply]
    exact B.bond_pos.mul_mul_conjTranspose_same _
  bond_comm {N} hN i j := by
    have hW := Matrix.piKronecker_const_isometry U hU N
    simp only [← singleKrausMap_placeAlong_ringWindow_of_unitary U hU hU' hN]
    rw [← Matrix.singleKrausMap_mul_of_isometry _ hW, ← Matrix.singleKrausMap_mul_of_isometry _ hW,
      B.bond_comm hN i j]

/-- The product of the conjugated bond is the conjugated product. -/
theorem CommutingBond.conj_product (hU : Uᴴ * U = 1) (hU' : U * Uᴴ = 1) (B : CommutingBond d)
    {N : ℕ} (hN : 2 ≤ N) :
    (B.conj U hU hU').product hN =
      singleKrausMap (Matrix.piKronecker fun _ : Fin N ↦ U) (B.product hN) :=
  (singleKrausMap_bondProduct_of_unitary U hU hU' hN B.bond).symm

/-- An orthogonal commuting sector family in another orthonormal basis of the one-site space. -/
noncomputable def OrthogonalCommutingSectorFamily.changePhysicalBasis
    {A : (s : Fin g) → MPOTensor d (dim s)} (F : OrthogonalCommutingSectorFamily A)
    (hU : Uᴴ * U = 1) (hU' : U * Uᴴ = 1) :
    OrthogonalCommutingSectorFamily fun s ↦
      PhysicalSectorFactorization.changePhysicalBasis U (A s) where
  projection s := U * F.projection s * Uᴴ
  projection_isOrthogonal s := by
    refine ⟨Matrix.isHermitian_mul_mul_conjTranspose U (F.projection_isOrthogonal s).1, ?_⟩
    calc
      _ = U * (F.projection s * (Uᴴ * U) * F.projection s) * Uᴴ := by
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [hU, Matrix.mul_one, (F.projection_isOrthogonal s).2]
  projection_orthogonal {s t} hst := by
    calc
      _ = U * (F.projection s * (Uᴴ * U) * F.projection t) * Uᴴ := by
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [hU, Matrix.mul_one, F.projection_orthogonal hst]; simp
  bondData s := (F.bondData s).conj U hU hU'
  bond_supported s := by
    have hW := Matrix.piKronecker_const_isometry U hU 2
    have h : twoSiteSectorProjection (U * F.projection s * Uᴴ) =
        singleKrausMap (Matrix.piKronecker fun _ : Fin 2 ↦ U)
          (twoSiteSectorProjection (F.projection s)) := by
      rw [← piKronecker_two_eq_twoSiteSectorProjection,
        ← piKronecker_two_eq_twoSiteSectorProjection, singleKrausMap_apply,
        Matrix.conjTranspose_piKronecker, Matrix.piKronecker_mul, Matrix.piKronecker_mul]
    rw [h]
    change _ * singleKrausMap _ _ * _ = singleKrausMap _ _
    rw [← Matrix.singleKrausMap_mul_of_isometry _ hW, ← Matrix.singleKrausMap_mul_of_isometry _ hW,
      F.bond_supported s]
  realizes_mpo s N hN := by
    obtain ⟨c, hc, h⟩ := F.realizes_mpo s N hN
    refine ⟨c, hc, ?_⟩
    rw [← singleKrausMap_piKronecker_mpo, h, map_smul, CommutingBond.conj_product]

private theorem changePhysicalBasis_conjTranspose_cancel (hU' : U * Uᴴ = 1) (M : MPOTensor d D) :
    PhysicalSectorFactorization.changePhysicalBasis U
      (PhysicalSectorFactorization.changePhysicalBasis Uᴴ M) = M := by
  rw [changePhysicalBasis_changePhysicalBasis, hU']
  funext ⟨i, j⟩
  ext p q
  simp [PhysicalSectorFactorization.changePhysicalBasis, physicalSlice]

/-- Joint one-letter span descends along a change of the physical basis. -/
theorem wordTupleSpanTop_one_of_changePhysicalBasis {A : (s : Fin g) → MPOTensor d (dim s)}
    (h : MPSTensor.WordTupleSpanTop
      (fun s ↦ PhysicalSectorFactorization.changePhysicalBasis U (A s)) 1) :
    MPSTensor.WordTupleSpanTop A 1 := by
  rw [MPSTensor.wordTupleSpanTop_one_iff] at h ⊢
  rw [eq_top_iff, ← h, Submodule.span_le]
  rintro _ ⟨⟨i, j⟩, rfl⟩
  have h1 : (fun s ↦ PhysicalSectorFactorization.changePhysicalBasis U (A s) (i, j)) =
      ∑ p : Fin d × Fin d, (U i p.1 * star (U j p.2)) • fun s ↦ A s p := by
    funext s
    rw [changePhysicalBasis_apply_eq_sum, Finset.sum_apply]
    rfl
  change (fun s ↦ PhysicalSectorFactorization.changePhysicalBasis U (A s) (i, j)) ∈ _
  rw [h1]
  exact Submodule.sum_mem _ fun p _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩)

end Unitary

/-- **The GSNNCH form at length four matches the blocks.** Let the operators of a matrix product
density operator tensor `M` be sums, with positive multiplicities, of those of tensors `K s` with
joint one-letter span. If the operator of `M` at length four has the form of Definition 4.8, then
every `K s` generates matrix product density operators, and the `K s` have commuting-bond products
with pairwise orthogonal one-site supports, one bond for all lengths `N ≥ 2`.

Source: arXiv:1606.00608, Definition 4.8, lines 838--850, and Appendix C.2, Proposition
`prop4to2`, lines 1801--1808. -/
theorem isMPDO_and_nonempty_orthogonalCommutingSectorFamily
    (M : MPOTensor d D) (K : (s : Fin g) → MPOTensor d (dim s)) (m : Fin g → ℕ)
    (hm : ∀ s, 0 < m s)
    (hM : ∀ N : ℕ, 0 < N → mpo M N = ∑ s, (m s : ℂ) • mpo (K s) N)
    (hspan : MPSTensor.WordTupleSpanTop K 1) (hMPDO : IsMPDO M)
    (hform : HasGSNNCHFormAt (mpo M 4)) :
    (∀ s, IsMPDO (K s)) ∧ Nonempty (OrthogonalCommutingSectorFamily K) := by
  obtain ⟨data, hdata⟩ := hform
  obtain ⟨B, hBpos, hBcomm, -, hB⟩ := data.exists_singleBond hdata
  obtain ⟨k, dl, dr, e, U, η, hUmem, -, -, hη, hdec⟩ :=
    Matrix.exists_positive_etaPair_decomposition_of_overlappingLifts_commute
      (pairBondMatrix B) (hBpos.submatrix _) hBcomm
  have hU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hUmem
  have hU' : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hUmem
  have hV : (Uᴴ)ᴴ * Uᴴ = 1 := by rwa [Matrix.conjTranspose_conjTranspose]
  have hV' : Uᴴ * (Uᴴ)ᴴ = 1 := by rwa [Matrix.conjTranspose_conjTranspose]
  let A (s : Fin g) := PhysicalSectorFactorization.changePhysicalBasis Uᴴ (K s)
  have hKA : (fun s ↦ PhysicalSectorFactorization.changePhysicalBasis U (A s)) = K :=
    funext fun s ↦ changePhysicalBasis_conjTranspose_cancel U hU' (K s)
  have hAspan : MPSTensor.WordTupleSpanTop A 1 :=
    wordTupleSpanTop_one_of_changePhysicalBasis U (by rwa [hKA])
  have hsum (N : ℕ) (hN : 0 < N) : ∑ s, (m s : ℂ) • mpo (A s) N =
      singleKrausMap (Matrix.piKronecker fun _ : Fin N ↦ Uᴴ) (mpo M N) := by
    simp only [hM N hN, map_sum, map_smul, singleKrausMap_piKronecker_mpo, A]
  have hE : (FourCycle.etaSplitting dl dr e η).Closes (fun s ↦ (m s : ℂ)) A := by
    refine FourCycle.closes_of_four dl dr e η ?_
    rw [hsum 4 (by decide), hB, singleKrausMap_bondProduct_of_unitary Uᴴ hV hV']
    simp only [singleKrausMap_sitewise_conjTranspose_two_eq]
    apply (Matrix.reindex (Matrix.etaCyclicEdgeEquiv dl dr e)
      (Matrix.etaCyclicEdgeEquiv dl dr e)).injective
    rw [reindex_mpo_cyclicEdgeWeightTensor_etaCyclicEdgeWeight]
    exact reindex_product_placeAlong_ringWindow_of_etaPair_decomposition _ dl dr e η _ hdec
  have hA : ∀ s, IsMPDO (A s) := by
    refine FourCycle.isMPDO_block dl dr e η hm hE hAspan fun N hN ↦ ?_
    rw [hsum N hN, singleKrausMap_apply]
    exact (hMPDO N hN).mul_mul_conjTranspose_same _
  constructor
  · intro s N hN
    rw [← hKA, ← singleKrausMap_piKronecker_mpo, singleKrausMap_apply]
    exact (hA s N hN).mul_mul_conjTranspose_same _
  · obtain ⟨F⟩ := FourCycle.nonempty_family_of_closes dl dr e η hη
      (fun s ↦ Nat.cast_ne_zero.mpr (hm s).ne') hE hAspan hA
    rw [← hKA]
    exact ⟨F.changePhysicalBasis U hU hU'⟩

end MPOTensor
