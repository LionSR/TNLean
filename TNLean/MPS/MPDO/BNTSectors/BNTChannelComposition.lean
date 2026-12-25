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
measure the sector, apply its channel, and prepare a fixed state outside all sectors. This is
applied to the closures of an exact canonical BNT sum, whose common-weight-absorbed representatives
have orthogonal supports.

## Main results

* `exists_isChannel_apply_sum_of_orthogonal`: channels on orthogonal sectors.
* `MPOTensor.exists_pairwise_orthogonal_twoSided_physicalSupport_commonWeightAbsorbedBasis`: the
  physical supports of the absorbed representatives.
* `MPOTensor.exists_isChannel_physCloseN_of_orthogonalSupports`: channels between the closures of
  a canonical BNT sum at two lengths.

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

/-- The physical slices of a blocked tensor, with the first site split off. -/
theorem physicalSlice_blockOp_succ (K : MPTensor (α × α) (Fin D)) (n : ℕ) (b a : Fin D) :
    physicalSlice (K.blockOp (n + 1)) b a =
      (∑ c, physicalSlice K b c ⊗ₖ physicalSlice (K.blockOp n) c a).submatrix
        (Fin.consEquiv fun _ ↦ α).symm (Fin.consEquiv fun _ ↦ α).symm := by
  ext i j
  simp [physicalSlice, Matrix.mul_apply, Matrix.sum_apply, Fin.consEquiv, Fin.tail_def]

private theorem isStarProjection_kronecker_one {β : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] {P : Matrix α α ℂ} (hP : IsStarProjection P) :
    IsStarProjection (P ⊗ₖ (1 : Matrix β β ℂ)) := by
  rw [isStarProjection_iff'] at hP ⊢
  rw [Matrix.star_eq_conjTranspose] at hP ⊢
  rw [← Matrix.mul_kronecker_mul, hP.1, Matrix.one_mul, Matrix.conjTranspose_kronecker, hP.2,
    Matrix.conjTranspose_one]
  exact ⟨rfl, rfl⟩

/-- **Channels between chain lengths, sector by sector.** Let `M` be an exact canonical BNT sum with
copy-independent weights whose absorbed representatives have pairwise orthogonal physical supports.
If for every representative some channel takes its closures of `m + 1` sites to its closures of
`n + 1` sites, then one channel does this for `M`. The supports need not resolve the identity.

The sector is measured on the first site of the input. For a virtual boundary `X` the boundary of a
representative is the sum of the diagonal copy blocks of `G⁻¹ * X * G`, at both lengths.

Source: arXiv:1606.00608, Appendix C.2, lines 1646--1665 and 1810--1825. -/
theorem exists_isChannel_physCloseN_of_orthogonalSupports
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
    {m n : ℕ}
    (hΦ : ∀ s, ∃ Φ : Matrix (Fin (m + 1) → Fin d) (Fin (m + 1) → Fin d) ℂ →ₗ[ℂ]
        Matrix (Fin (n + 1) → Fin d) (Fin (n + 1) → Fin d) ℂ,
      IsChannel Φ ∧ ∀ X, Φ (physCloseN (S.commonWeightAbsorbedBasis hWeight s) (m + 1) X) =
        physCloseN (S.commonWeightAbsorbedBasis hWeight s) (n + 1) X) :
    ∃ Φ : Matrix (Fin (m + 1) → Fin d) (Fin (m + 1) → Fin d) ℂ →ₗ[ℂ]
        Matrix (Fin (n + 1) → Fin d) (Fin (n + 1) → Fin d) ℂ,
      IsChannel Φ ∧ ∀ X, Φ (physCloseN M (m + 1) X) = physCloseN M (n + 1) X := by
  classical
  obtain _ | _ := isEmpty_or_nonempty (Fin d)
  · exact ⟨0, ⟨isCPMap_zero, fun _ ↦ by simp [Matrix.trace]⟩, fun _ ↦ Subsingleton.elim _ _⟩
  choose Φ hΦ hΦK using hΦ
  let e := (Fin.consEquiv fun _ : Fin (m + 1) ↦ Fin d).symm
  have hs (s X) : (P s ⊗ₖ 1).submatrix e e *
        physCloseN (S.commonWeightAbsorbedBasis hWeight s) (m + 1) X =
          physCloseN (S.commonWeightAbsorbedBasis hWeight s) (m + 1) X ∧
      physCloseN (S.commonWeightAbsorbedBasis hWeight s) (m + 1) X * (P s ⊗ₖ 1).submatrix e e =
        physCloseN (S.commonWeightAbsorbedBasis hWeight s) (m + 1) X := by
    simp only [← physClose1_blockOp_eq_physCloseN, physClose1_eq_sum_physicalSlice,
      physicalSlice_blockOp_succ, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
      e, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
      (hSupport s _ _).1, (hSupport s _ _).2, and_self]
  have hP (s) : IsStarProjection
      ((P s ⊗ₖ (1 : Matrix (Fin m → Fin d) (Fin m → Fin d) ℂ)).submatrix e e) := by
    have h := isStarProjection_kronecker_one (β := Fin m → Fin d) (hProj s).isStarProjection
    rw [isStarProjection_iff', Matrix.star_eq_conjTranspose] at h ⊢
    rw [Matrix.submatrix_mul_equiv, h.1, Matrix.conjTranspose_submatrix, h.2]
    exact ⟨rfl, rfl⟩
  have hPP {s t} (h : s ≠ t) :
      (P s ⊗ₖ (1 : Matrix (Fin m → Fin d) (Fin m → Fin d) ℂ)).submatrix e e *
        (P t ⊗ₖ 1).submatrix e e = 0 := by
    rw [Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, hOrth h, Matrix.zero_kronecker]
    rfl
  obtain ⟨Ψ, hΨ, hΨc⟩ := exists_isChannel_apply_sum_of_orthogonal _ hP hPP Φ hΦ
  refine ⟨Ψ, hΨ, fun X ↦ ?_⟩
  simp only [physCloseN_eq_sum_commonWeightAbsorbedBasis_of_gauge_toTensor S hWeight M G hG]
  rw [hΨc _ fun s ↦ hs s _]
  exact Finset.sum_congr rfl fun s _ ↦ hΦK s _

end MPOTensor
