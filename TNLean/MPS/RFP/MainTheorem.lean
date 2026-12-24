/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.ParentHamiltonian.Commuting.Defs
public import TNLean.MPS.CanonicalForm.BNTPresentation.Refinement
public import TNLean.MPS.CanonicalForm.RenormalizationFixedPoint.BNTOrthogonality
import TNLean.MPS.CanonicalForm.BNTPresentation.Characterization
import TNLean.MPS.ParentHamiltonian.BlockGroundSpace.CanonicalBlockGroundSpaceAtInjectivityLength
import TNLean.MPS.CanonicalForm.NormalBlocks.NormalTensorDichotomy
import TNLean.MPS.ParentHamiltonian.Commuting.SectorGraph.BeigiLoopBNTIdentification
import TNLean.MPS.RFP.NNCPHMultiSector
import TNLean.MPS.RFP.ZCLCharacterization
import TNLean.MPS.ParentHamiltonian.BlockGroundSpace.BlockSumGroundSpace
import TNLean.MPS.Tensor.DirectSum.BlockGauge
import TNLean.MPS.Tensor.GroundSpace.GroundSpace
import TNLean.MPS.Tensor.GroundSpace.ParentHamiltonianBasic

/-!
# Fixed points, zero correlation length and commuting parent Hamiltonians

Let `A` be a tensor in canonical form with a basis of normal tensors `B_1, …, B_g`, arbitrary
nonzero weights and arbitrary multiplicities. This file proves that the following are equivalent:

1. `⨁_j B_j` is a renormalization fixed point;
2. `A` has zero correlation length for regions at positive distance;
3. the nearest-neighbor parent Hamiltonians of `A` have commuting terms, and on every ring of more
   than two sites their ground space is spanned by the vectors of the `B_j`.

The third condition involves `A` only through its two-site ground space, which is that of
`⨁_j B_j`; the second involves the weights only through a boundary matrix
(`TNLean.MPS.RFP.ZCLCharacterization`).

**Local fix (arXiv:1606.00608, Theorem 3.10, lines 534--541):** the printed first condition is that
`A` itself is a fixed point. Neither of the other two conditions depends on the weights of `A`,
whereas being a fixed point does, so the printed equivalence fails, and the fixed point has to be
`⨁_j B_j`. The distance of the two regions has to be positive. See
`docs/paper-gaps/cpsv16_nncph_ground_state_scope.tex` and
`docs/paper-gaps/cpsv16_pure_zcl_local_orthogonality_scope.tex`.

## References

* Cirac, Pérez-García, Schuch, Verstraete, arXiv:1606.00608, Definition 3.9 and Theorem 3.10,
  lines 517--541, and the proofs at lines 1248--1307.
-/

@[expose] public section

open MPTensor

open scoped Matrix BigOperators

namespace MPSTensor

/-- The nearest-neighbor parent-Hamiltonian condition depends on the tensor only through its
two-site ground space, and on the basis tensors only through their matrix product vectors
(arXiv:1606.00608, Definition 3.9, lines 517--524). -/
theorem hasNNCPHGroundSpaces_congr {α : Type*} [Fintype α] [DecidableEq α] {D D' g g' : ℕ}
    {A : MPTensor α (Fin D)} {A' : MPTensor α (Fin D')} {dim : Fin g → ℕ} {dim' : Fin g' → ℕ}
    {B : (j : Fin g) → MPTensor α (Fin (dim j))} {B' : (j : Fin g') → MPTensor α (Fin (dim' j))}
    (hA : groundSpace A 2 = groundSpace A' 2)
    (hB : ∀ N, 2 < N → bntMPSVectorSpan B N = bntMPSVectorSpan B' N) :
    HasNNCPHGroundSpaces A B ↔ HasNNCPHGroundSpaces A' B' := by
  refine forall₂_congr fun N hN ↦ ?_
  have : NeZero N := ⟨by omega⟩
  simp only [HasNNCPHGroundSpace, IsNNCPH, IsCommutingParentHam,
    parentRingInteraction_eq_of_groundSpace_eq hA, hB N hN]

variable {d D : ℕ} {A : MPSTensor d D} {P : SectorDecomposition (Fin d)}

namespace IsBNTSectorPresentation

/-- The ground space of a tensor in canonical form on a segment is that of the direct sum of the
tensors of any basis of normal tensors presenting it. The weights are nonzero, so they and the
multiplicities do not matter (arXiv:1606.00608, eq. `II_CF1` and `decBSV`, lines 237--301). -/
theorem groundSpace_eq_directSumTensor_basis (h : IsBNTSectorPresentation A P)
    (hCF : IsCanonicalForm A) {L : ℕ} (hL : 0 < L) :
    groundSpace A L = groundSpace (directSumTensor P.basis) L := by
  obtain ⟨data⟩ := hCF
  have hr : 0 < data.r := by
    by_contra hr
    obtain ⟨N, hN, hne⟩ := h.exists_pos_mpvState_ne_zero
    refine hne (PiLp.ext fun σ ↦ ?_)
    have : IsEmpty (Fin data.r) := by
      rw [Nat.eq_zero_of_not_pos hr]
      infer_instance
    rw [mpvState_apply, data.mpv_eq_sum_weight_pow hN]
    simp
  have hQ := data.bntRefinement.isBNTSectorPresentation hr
  set Q := data.bntRefinement.representativeSectorDecomposition
  obtain ⟨β, hβ⟩ := SectorDecomposition.exists_equiv_mpvBlockPhaseEquiv h.basis_normal
    h.blocks_not_gaugePhaseEquiv hQ.basis_normal hQ.blocks_not_gaugePhaseEquiv
    (Filter.eventually_atTop.2 ⟨1, fun N hN ↦ ⟨1, one_ne_zero, fun σ ↦ by
      rw [one_mul, ← h.sameMPV₂Pos N hN σ, hQ.sameMPV₂Pos N hN σ]⟩⟩)
  have hblock (k : Fin Q.basisCount) :
      groundSpace (P.basis (β k)) L = groundSpace (Q.basis k) L := by
    have key {D₁ D₂ : ℕ} {X : MPSTensor d D₁} {Y : MPSTensor d D₂} (hX : IsNormalTensor X)
        (hY : IsNormalTensor Y) (hXY : MPVBlockPhaseEquiv X Y) :
        groundSpace X L = groundSpace Y L := by
      obtain ⟨rfl, hg⟩ := hXY.dim_eq_and_gaugePhaseEquiv_of_isNormalTensor hX hY
      exact hg.groundSpace_eq L
    exact key (h.basis_normal _) (hQ.basis_normal k) (hβ k)
  rw [data.groundSpace_eq_iSup_representatives hL, ← toTensorFromBlocks_one_eq_directSumTensor,
    groundSpace_toTensorFromBlocks_eq_iSup _ _ (fun _ ↦ one_ne_zero), ← β.iSup_comp]
  exact (iSup_congr hblock).symm

/-- For a tensor in canonical form with a basis of normal tensors `B_j`, arbitrary weights and
multiplicities, the nearest-neighbor parent Hamiltonians have commuting terms and ground spaces
spanned by the vectors of the `B_j` if and only if `⨁_j B_j` is a renormalization fixed point
(arXiv:1606.00608, Theorem 3.10 (i) and (iii), lines 534--541 and 1305--1307). -/
theorem hasNNCPHGroundSpaces_iff_isTransferIdempotent (h : IsBNTSectorPresentation A P)
    (hCF : IsCanonicalForm A) :
    HasNNCPHGroundSpaces A P.basis ↔ IsTransferIdempotent (directSumTensor P.basis) := by
  obtain ⟨B, hGauge, hB, -⟩ := h.exists_leftCanonical_withBasis
  have hSum : GaugeEquiv (directSumTensor P.basis) (directSumTensor B) := by
    rw [← toTensorFromBlocks_one_eq_directSumTensor, ← toTensorFromBlocks_one_eq_directSumTensor]
    exact gaugeEquiv_toTensorFromBlocks_of_blockGauge (fun _ ↦ 1) _ _ hGauge
  have hSpan (N : ℕ) (_ : 2 < N) : bntMPSVectorSpan P.basis N = bntMPSVectorSpan B N := by
    have hv : (fun j ↦ (mpv (P.basis j) : NSiteSpace (Fin d) N)) = fun j ↦ mpv (B j) :=
      funext fun j ↦ funext fun σ ↦ GaugeEquiv.sameMPV (hGauge j) N σ
    exact congrArg (fun v ↦ Submodule.span ℂ (Set.range v)) hv
  rw [hasNNCPHGroundSpaces_congr
      ((h.groundSpace_eq_directSumTensor_basis hCF two_pos).trans (hSum.groundSpace_eq 2)) hSpan,
    hSum.isTransferIdempotent_iff]
  exact ⟨hB.isTransferIdempotent_basisDirectSum_of_hasNNCPHGroundSpaces,
    hB.rfp_implies_hasNNCPHGroundSpaces_basisDirectSum⟩

/-- **Corrected Theorem 3.10 of arXiv:1606.00608 (lines 534--541).** For a tensor `A` in canonical
form with a basis of normal tensors `B_j`, with arbitrary nonzero weights and multiplicities, the
following are equivalent: `⨁_j B_j` is a renormalization fixed point; `A` has zero correlation
length for regions at positive distance; the nearest-neighbor parent Hamiltonians of `A` commute
and have ground spaces spanned by the vectors of the `B_j`. -/
theorem tfae_isTransferIdempotent_zcl_nncph (h : IsBNTSectorPresentation A P)
    (hCF : IsCanonicalForm A) :
    [IsTransferIdempotent (directSumTensor P.basis), IsPositiveGapBNTZCL A P.basis,
      HasNNCPHGroundSpaces A P.basis].TFAE := by
  tfae_have 1 ↔ 2 := h.isPositiveGapBNTZCL_iff_isTransferIdempotent.symm
  tfae_have 1 ↔ 3 := (h.hasNNCPHGroundSpaces_iff_isTransferIdempotent hCF).symm
  tfae_finish

end IsBNTSectorPresentation

end MPSTensor
