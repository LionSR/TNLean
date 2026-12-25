/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.CanonicalForm.SimpleMPO.BNTLayerOrthogonality
public import TNLean.MPS.CanonicalForm.SimpleMPO.CommonWeightAbsorption
public import TNLean.MPS.Operator.DensityOperator.RFPViaTS
public import TNLean.MPS.Operator.PhysicalSector.PhysicalSectorFactorization
public import TNLean.MPS.Operator.Product.BlockOp
public import TNLean.MPS.Tensor.Gauge.WordTupleGauge
public import QICLean.Algebra.Hermitian.OrthogonalProjection
import QICLean.Algebra.Hermitian.PositiveSemidefiniteNormalization
import QICLean.Channel.KrausMap.ProjectiveResolution
import QICLean.Channel.KrausMap.SupportCompletion
import TNLean.MPS.CanonicalForm.SimpleMPO.PhysicalSupportRestriction
import TNLean.MPS.MPDO.BNTSectors.BNTBoundaryDecomposition
import TNLean.MPS.Operator.PhysicalSector.PhysicalSectorProductRealization

/-!
# Renormalization channels across BNT sectors

Channels acting on matrices supported on pairwise orthogonal sectors combine into one channel:
measure the sector, apply its channel, and prepare a fixed state outside all sectors. Hence a tensor
whose closures are sums of closures of fixed points with orthogonal physical supports is a fixed
point. This is applied to the two-site blocking of an exact canonical BNT sum, whose
common-weight-absorbed representatives have orthogonal supports.

## Main results

* `exists_isChannel_apply_sum_of_orthogonal`: channels on orthogonal sectors.
* `MPOTensor.isRFPViaTS_of_orthogonalSectors`: fixed points on orthogonal sectors.
* `MPOTensor.exists_pairwise_orthogonal_twoSided_physicalSupport_commonWeightAbsorbedBasis`: the
  physical supports of the absorbed representatives.
* `MPOTensor.blockTwo_isRFPViaTS_of_commonWeightAbsorbedBNTChannels_of_orthogonalSupports`: the
  blocked canonical BNT sum.

## References

* [Cirac--Perez-Garcia--Schuch--Verstraete 2017] arXiv:1606.00608, Appendix C.2, lines 1383--1450,
  1634--1691 and 1810--1825.
-/

@[expose] public section

open scoped Matrix BigOperators ComplexOrder Kronecker

/-- **Channels on orthogonal sectors.** Let `p s` be pairwise orthogonal projections and `F s`
channels. There is one channel which, on a sum of matrices `c s` supported on the `p s`, applies
`F s` to the summand `c s`: measure the sector, and prepare a fixed state outside all sectors.

Source: arXiv:1606.00608, Appendix C.2, lines 1810--1817. -/
theorem exists_isChannel_apply_sum_of_orthogonal {ι α β : Type*} [Fintype ι] [Fintype α]
    [Fintype β] [Nonempty β] (p : ι → Matrix α α ℂ)
    (hp : ∀ s, IsStarProjection (p s)) (horth : ∀ {s t}, s ≠ t → p s * p t = 0)
    (F : ι → Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ) (hF : ∀ s, IsChannel (F s)) :
    ∃ E : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ, IsChannel E ∧
      ∀ c : ι → Matrix α α ℂ, (∀ s, p s * c s = c s ∧ c s * p s = c s) →
        E (∑ s, c s) = ∑ s, F s (c s) := by
  classical
  have hq (s : ι) : p s * ∑ t, p t = p s := by
    rw [Finset.mul_sum, Finset.sum_eq_single s (fun t _ h ↦ horth h.symm) (by simp),
      (hp s).isIdempotentElem.eq]
  have hQ : IsStarProjection (∑ s, p s) := by
    rw [isStarProjection_iff']
    refine ⟨by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun s _ ↦ hq s, ?_⟩
    rw [star_sum]
    exact Finset.sum_congr rfl fun s _ ↦ (hp s).isSelfAdjoint.star_eq
  let o : β := Classical.arbitrary β
  -- the complement of the projections is one more sector, on which a fixed state is prepared
  let P : Option ι → Matrix α α ℂ := fun s ↦ s.elim (1 - ∑ t, p t) p
  let G : Option ι → Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ := fun s ↦
    s.elim (Matrix.tracePrepareMap (Matrix.normalizePosSemidef o 1)) F
  refine ⟨∑ s, G s ∘ₗ singleKrausMap (P s),
    isChannel_sum_comp_singleKrausMap_of_starProjectionResolution P G ?_ ?_ ?_, fun c hc ↦ ?_⟩
  · rintro (_ | s)
    exacts [hQ.one_sub, hp s]
  · simp [P, Fintype.sum_option]
  · rintro (_ | s)
    exacts [Matrix.tracePrepareMap_isChannel _
      (Matrix.normalizePosSemidef_posSemidef o Matrix.PosSemidef.one)
      (Matrix.normalizePosSemidef_trace o Matrix.PosSemidef.one), hF s]
  · have hs (s : ι) : p s * ∑ t, c t = c s := by
      rw [Finset.mul_sum, Finset.sum_eq_single s (fun t _ h ↦ ?_) (by simp), (hc s).1]
      rw [← (hc t).1, ← Matrix.mul_assoc, horth h.symm, Matrix.zero_mul]
    have h0 : (1 - ∑ s, p s) * ∑ t, c t = 0 := by
      rw [Matrix.sub_mul, Matrix.one_mul, Finset.sum_mul, Finset.sum_congr rfl fun s _ ↦ hs s,
        sub_self]
    have hstar (s : ι) : (p s)ᴴ = p s := (hp s).isSelfAdjoint.star_eq
    simp only [Fintype.sum_option, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.comp_apply,
      P, G, Option.elim, singleKrausMap_apply, h0, hs, hstar, (hc _).2, Matrix.zero_mul, map_zero,
      zero_add]

namespace MPOTensor

open MPTensor

variable {α : Type*} {d D : ℕ}

/-- Common-weight-absorbed BNT representatives with positive neighboring operators and
orthogonal vertical layers have pairwise orthogonal two-sided physical support projections.

This combines the standing one-site spanning condition with the local physical-sector
factorization and pointwise positivity of its neighboring operators; no trace factorization is
required.  It constructs the sector supports but does not assert that their sum is the identity.

Source: arXiv:1606.00608, Appendix C.2, equations `CFK`, `AppUkU=rl`, `Appetakhetc`,
`AppKxKy=0`, and `PjKiPj`, lines 1383--1450 and 1634--1691. -/
theorem exists_pairwise_orthogonal_twoSided_physicalSupport_commonWeightAbsorbedBasis
    (S : MPSTensor.SectorDecomposition (Fin d × Fin d))
    (hWeight : ∀ (j : Fin S.basisCount) (q q' : Fin (S.copies j)),
      S.weight j q = S.weight j q')
    (hSpan : MPSTensor.WordTupleSpanTop S.basis 1)
    (F : (s : Fin S.basisCount) → PhysicalSectorFactorization
      (S.commonWeightAbsorbedBasis hWeight s))
    (hNeighbor : ∀ s q h, ((F s).neighboringOperator q h).PosSemidef)
    (hLayer : IsBNTLayerOrthogonal
      (fun s ↦ S.commonWeightAbsorbedBasis hWeight s)) :
    ∃ P : Fin S.basisCount → Matrix (Fin d) (Fin d) ℂ,
      (∀ s, IsOrthogonalProjection (P s)) ∧
      (∀ {s t}, s ≠ t → P s * P t = 0) ∧
      (∀ s (β α : Fin (S.basisDim s)),
        P s * physicalSlice (S.commonWeightAbsorbedBasis hWeight s) β α =
            physicalSlice (S.commonWeightAbsorbedBasis hWeight s) β α ∧
          physicalSlice (S.commonWeightAbsorbedBasis hWeight s) β α * P s =
            physicalSlice (S.commonWeightAbsorbedBasis hWeight s) β α) := by
  apply exists_pairwise_orthogonal_twoSided_physicalSupport
  · exact fun s ↦ commonWeightAbsorbedBasis_isInjective S hWeight hSpan s
  · exact fun s ↦ (F s).isMPDO_of_neighboringOperator_pos (hNeighbor s)
  · exact hLayer

/-- The one-site closure is a linear combination of the physical slices. -/
theorem physClose1_eq_sum_physicalSlice (K : MPTensor (α × α) (Fin D))
    (X : Matrix (Fin D) (Fin D) ℂ) :
    physClose1 K X = ∑ b, ∑ a, X a b • physicalSlice K b a := by
  ext i j
  simp [Matrix.trace, Matrix.mul_apply, Matrix.sum_apply, physicalSlice, mul_comm]

/-- The two-site closure is a linear combination of tensor products of physical slices. -/
theorem physClose2_eq_sum_physicalSlice (K : MPTensor (α × α) (Fin D))
    (X : Matrix (Fin D) (Fin D) ℂ) :
    physClose2 K X = ∑ b, ∑ a, ∑ c, X a b • (physicalSlice K b c ⊗ₖ physicalSlice K c a) := by
  ext i j
  simp [Matrix.trace, Matrix.mul_apply, Matrix.sum_apply, physicalSlice, Finset.sum_mul,
    mul_comm (X _ _)]

/-- The physical slices of a two-site blocking are sums of tensor products of physical slices. -/
theorem physicalSlice_blockOp_two (K : MPTensor (α × α) (Fin D)) (b a : Fin D) :
    physicalSlice (K.blockOp 2) b a =
      (∑ c, physicalSlice K b c ⊗ₖ physicalSlice K c a).submatrix (finTwoArrowEquiv α)
        (finTwoArrowEquiv α) := by
  ext i j
  simp [physicalSlice, Matrix.mul_apply, Matrix.sum_apply]

variable [Fintype α]

private theorem isStarProjection_kronecker_one [DecidableEq α] {P : Matrix α α ℂ}
    (hP : IsStarProjection P) :
    IsStarProjection (P ⊗ₖ (1 : Matrix α α ℂ)) := by
  rw [isStarProjection_iff'] at hP ⊢
  rw [Matrix.star_eq_conjTranspose] at hP ⊢
  rw [← Matrix.mul_kronecker_mul, hP.1, Matrix.one_mul, Matrix.conjTranspose_kronecker, hP.2,
    Matrix.conjTranspose_one]
  exact ⟨rfl, rfl⟩

/-- **Fixed points on orthogonal sectors.** Let the one-site and two-site closures of `M` be sums of
closures of tensors `K s`, with the same boundaries at both lengths, and let the physical slices of
the `K s` be supported on pairwise orthogonal projections. If every `K s` is a renormalization fixed
point via trace-preserving completely positive maps, so is `M`.

Source: arXiv:1606.00608, Appendix C.2, lines 1810--1825. -/
theorem isRFPViaTS_of_orthogonalSectors {ι : Type*} [Fintype ι] {dim : ι → ℕ}
    (M : MPTensor (α × α) (Fin D)) (K : (s : ι) → MPTensor (α × α) (Fin (dim s)))
    (P : ι → Matrix α α ℂ) (hP : ∀ s, IsStarProjection (P s))
    (horth : ∀ {s t}, s ≠ t → P s * P t = 0)
    (hsupp : ∀ s b a, P s * physicalSlice (K s) b a = physicalSlice (K s) b a ∧
      physicalSlice (K s) b a * P s = physicalSlice (K s) b a)
    (Y : Matrix (Fin D) (Fin D) ℂ → (s : ι) → Matrix (Fin (dim s)) (Fin (dim s)) ℂ)
    (h₁ : ∀ X, physClose1 M X = ∑ s, physClose1 (K s) (Y X s))
    (h₂ : ∀ X, physClose2 M X = ∑ s, physClose2 (K s) (Y X s))
    (hK : ∀ s, IsRFPViaTS (K s)) : IsRFPViaTS M := by
  classical
  obtain _ | _ := isEmpty_or_nonempty α
  · exact ⟨0, 0, ⟨isCPMap_zero, fun _ ↦ by simp [Matrix.trace]⟩,
      ⟨isCPMap_zero, fun _ ↦ by simp [Matrix.trace]⟩, fun _ ↦ Subsingleton.elim _ _,
      fun _ ↦ Subsingleton.elim _ _⟩
  choose S T hS hT hSK hTK using hK
  have h₁s (s : ι) (X) : P s * physClose1 (K s) X = physClose1 (K s) X ∧
      physClose1 (K s) X * P s = physClose1 (K s) X := by
    simp only [physClose1_eq_sum_physicalSlice, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul,
      Matrix.smul_mul, (hsupp s _ _).1, (hsupp s _ _).2, and_self]
  have h₂s (s : ι) (X) : (P s ⊗ₖ 1) * physClose2 (K s) X = physClose2 (K s) X ∧
      physClose2 (K s) X * (P s ⊗ₖ 1) = physClose2 (K s) X := by
    simp only [physClose2_eq_sum_physicalSlice, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul,
      Matrix.smul_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
      (hsupp s _ _).1, (hsupp s _ _).2, and_self]
  obtain ⟨S', hS', hS'c⟩ := exists_isChannel_apply_sum_of_orthogonal
    (fun s ↦ P s ⊗ₖ (1 : Matrix α α ℂ)) (fun s ↦ isStarProjection_kronecker_one (hP s))
    (fun h ↦ by rw [← Matrix.mul_kronecker_mul, horth h, Matrix.zero_kronecker]) S hS
  obtain ⟨T', hT', hT'c⟩ := exists_isChannel_apply_sum_of_orthogonal P hP horth T hT
  refine ⟨S', T', hS', hT', fun X ↦ ?_, fun X ↦ ?_⟩
  · rw [h₂, h₁, hS'c _ fun s ↦ h₂s s _]
    exact Finset.sum_congr rfl fun s _ ↦ hSK s _
  · rw [h₂, h₁, hT'c _ fun s ↦ h₁s s _]
    exact Finset.sum_congr rfl fun s _ ↦ hTK s _

/-- Identify a four-site chain configuration with two blocked physical
indices.

Source: arXiv:1606.00608, Appendix C.2, lines 1810--1825. -/
def blockedTwoChainEquiv (d : ℕ) :
    (Fin 4 → Fin d) ≃ (Fin 2 → Fin d) × (Fin 2 → Fin d) :=
  (_root_.finFourArrowEquiv (Fin d)).trans (blockOpTwoPairEquiv (Fin d)).symm

/-- The two-site closure of a two-site blocking is the four-site chain closure
in blocked physical coordinates.

Source: arXiv:1606.00608, Appendix C.2, lines 1810--1825. -/
theorem equivReindexMap_physCloseN_four_eq_physClose2_blockTwo
    (K : MPOTensor d D) (X : Matrix (Fin D) (Fin D) ℂ) :
    Matrix.equivReindexMap (blockedTwoChainEquiv d) (physCloseN K 4 X) =
      physClose2 (K.blockOp 2) X := by
  ext i j
  simp [Matrix.equivReindexMap, Matrix.coe_reindexLinearEquiv,
    blockedTwoChainEquiv, blockOpTwoPairEquiv, finTwoArrowEquiv,
    MPTensor.blockOp_apply, physCloseN, List.ofFn_succ, evalWord_cons,
    Matrix.mul_assoc]

/-- If the two-site blocking of a tensor is a renormalization fixed point, one channel sends every
two-site closure of the tensor to its four-site closure.

Source: arXiv:1606.00608, Definition 4.1, lines 645--659, and Appendix C.2, lines 1821--1825. -/
theorem IsRFPViaTS.exists_isChannel_two_to_four {K : MPOTensor d D}
    (h : IsRFPViaTS (K.blockOp 2)) :
    ∃ T : Matrix (Fin 2 → Fin d) (Fin 2 → Fin d) ℂ →ₗ[ℂ]
        Matrix (Fin 4 → Fin d) (Fin 4 → Fin d) ℂ,
      IsChannel T ∧ ∀ X : Matrix (Fin D) (Fin D) ℂ,
        T (physCloseN K 2 X) = physCloseN K 4 X := by
  obtain ⟨_, T, _, hT, _, hTclose⟩ := h
  refine ⟨Matrix.equivReindexMap (blockedTwoChainEquiv d).symm ∘ₗ T,
    isChannel_comp hT (Matrix.equivReindexMap_isChannel _), fun X ↦ ?_⟩
  rw [LinearMap.comp_apply, ← physClose1_blockOp_eq_physCloseN, hTclose,
    ← equivReindexMap_physCloseN_four_eq_physClose2_blockTwo, equivReindexMap_symm_apply_self]

/-- An exact canonical BNT reconstruction with copy-independent absorbed
weights has a blocked renormalization channel pair whenever its outer physical
supports are pairwise orthogonal and every absorbed representative has such a
pair. The supports need not resolve the physical identity.

The outer sector is measured on the first original site of the input, where the
projection is `P s ⊗ 1` on a blocked site. For a virtual boundary `X` the
boundary of a representative is the sum of the diagonal copy blocks of
`G⁻¹ * X * G`, at both lengths.

**Scope restriction (conditional channel composition):** In addition to the
source hypotheses, this theorem assumes that every absorbed representative
already has a blocked renormalization channel pair (`hRFP`). The printed
derivation of these pairs is false; see
<https://sirui-lu.com/QICLean/paper-gaps/cpgsv17_pf_rank_one.pdf>. It is not the
printed implication (iv) to (v) of Theorem 4.9.

Source: arXiv:1606.00608, Appendix C.2, lines 1646--1665 and 1810--1825. -/
theorem blockTwo_isRFPViaTS_of_commonWeightAbsorbedBNTChannels_of_orthogonalSupports
    (S : MPSTensor.SectorDecomposition (Fin d × Fin d))
    (hWeight : ∀ (j : Fin S.basisCount) (q q' : Fin (S.copies j)),
      S.weight j q = S.weight j q')
    (M : MPOTensor d S.totalDim)
    (G : GL (Fin S.totalDim) ℂ)
    (hG : ∀ i, M i =
      (G : Matrix (Fin S.totalDim) (Fin S.totalDim) ℂ) * S.toTensor i *
        (↑(G⁻¹) : Matrix (Fin S.totalDim) (Fin S.totalDim) ℂ))
    (P : Fin S.basisCount → Matrix (Fin d) (Fin d) ℂ)
    (hProj : ∀ s, IsOrthogonalProjection (P s))
    (hOrth : ∀ {s t}, s ≠ t → P s * P t = 0)
    (hSupport : ∀ s (β α : Fin (S.basisDim s)),
      P s * physicalSlice (S.commonWeightAbsorbedBasis hWeight s) β α =
          physicalSlice (S.commonWeightAbsorbedBasis hWeight s) β α ∧
        physicalSlice (S.commonWeightAbsorbedBasis hWeight s) β α * P s =
          physicalSlice (S.commonWeightAbsorbedBasis hWeight s) β α)
    (hRFP : ∀ s, IsRFPViaTS
      ((S.commonWeightAbsorbedBasis hWeight s).blockOp 2)) :
    IsRFPViaTS (M.blockOp 2) := by
  have hcl (N : ℕ) := physCloseN_eq_sum_commonWeightAbsorbedBasis_of_gauge_toTensor
    S hWeight M G hG N
  let e := finTwoArrowEquiv (Fin d)
  refine isRFPViaTS_of_orthogonalSectors (M.blockOp 2)
    (fun s ↦ (S.commonWeightAbsorbedBasis hWeight s).blockOp 2)
    (fun s ↦ (P s ⊗ₖ 1).submatrix e e) (fun s ↦ ?_) (fun h ↦ ?_) (fun s b a ↦ ?_) _
    (fun X ↦ by simp only [physClose1_blockOp_eq_physCloseN]; exact hcl 2 X)
    (fun X ↦ by
      simp only [← equivReindexMap_physCloseN_four_eq_physClose2_blockTwo, ← map_sum]
      rw [hcl 4 X]) hRFP
  · have h := isStarProjection_kronecker_one (hProj s).isStarProjection
    rw [isStarProjection_iff', Matrix.star_eq_conjTranspose] at h ⊢
    rw [Matrix.submatrix_mul_equiv, h.1, Matrix.conjTranspose_submatrix, h.2]
    exact ⟨rfl, rfl⟩
  · rw [Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, hOrth h, Matrix.zero_kronecker]
    rfl
  · rw [physicalSlice_blockOp_two, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
    simp only [Finset.mul_sum, Finset.sum_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
      Matrix.mul_one, (hSupport s _ _).1, (hSupport s _ _).2]
    exact ⟨rfl, rfl⟩

end MPOTensor
