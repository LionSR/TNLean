/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.CanonicalForm.NormalBlocks.Conjugation
import TNLean.MPS.CanonicalForm.SimpleMPU.FullSupport
import TNLean.MPS.Operator.Product.PhysicalAdjoint

/-!
# Reduced canonical-form-II data under physical adjunction

Physical adjunction of an MPO exchanges its two physical coordinates and conjugates every
coefficient. This file transports literal CPSV canonical-form-II data through that operation.
The construction preserves canonical form II unconditionally and preserves the reduced
full-active-support condition when it holds for the original data.

## Main definitions

* `MPSTensor.CanonicalFormIIData.physicalAdjointNormalizedFlattening`: transformed CFII data.

## References

* Cirac--Pérez-García--Schuch--Verstraete, arXiv:1606.00608, Appendix A,
  lines 1054--1077, for the literal canonical-form-II structure.
* Cirac--Pérez-García--Schuch--Verstraete, arXiv:1703.09188, equation `Erightleft`,
  lines 271--281, and equation `eq:transfer-op`, lines 336--340, for the MPU normalization context.
-/

open scoped Matrix BigOperators ComplexOrder

namespace MPOTensor

variable {d D : ℕ}

/-- The normalized tensor of the physical adjoint is obtained by applying entrywise complex
conjugation to every virtual matrix entry and exchanging the two physical indices of the pair
alphabet. -/
theorem normalizedFlattening_physicalAdjointTensor (U : MPOTensor d D) :
    normalizedFlattening (physicalAdjointTensor U) =
      Kraus.reindexPhysical (Equiv.prodComm (Fin d) (Fin d))
        (MPSTensor.mapStar (normalizedFlattening U)) := by
  funext ⟨i, j⟩
  ext β α
  simp [normalizedFlattening, Kraus.reindexPhysical, MPSTensor.mapStar,
    Matrix.smul_apply, Matrix.map_apply, RCLike.star_def]

end MPOTensor

namespace MPSTensor.CanonicalFormIIData

variable {d D : ℕ} {U : MPOTensor d D}

/-- Transport literal CPSV canonical-form-II data through physical adjunction.

The block count and dimensions are unchanged. We conjugate the weights, blocks, and ambient
coisometry entrywise, then exchange the two physical indices. A diagonal positive-definite
fixed point is real, so the same matrix remains fixed by the transformed transfer map.

The literal canonical-form-II structure is from arXiv:1606.00608, Appendix A,
lines 1054--1077. The normalization equations used here are the MPU context in
arXiv:1703.09188, equation `Erightleft`, lines 271--281, and equation `eq:transfer-op`,
lines 336--340. -/
noncomputable def physicalAdjointNormalizedFlattening
    (data : CanonicalFormIIData (MPOTensor.normalizedFlattening U)) :
    CanonicalFormIIData (MPOTensor.normalizedFlattening (MPOTensor.physicalAdjointTensor U)) where
  r := data.r
  dim := data.dim
  dim_pos := data.dim_pos
  weights := fun k ↦ star (data.weights k)
  weights_ne_zero := fun k ↦ star_ne_zero.mpr (data.weights_ne_zero k)
  blocks := fun k ↦ Kraus.reindexPhysical (Equiv.prodComm (Fin d) (Fin d))
    (MPSTensor.mapStar (data.blocks k))
  blocks_normal := fun k ↦
    (MPTensor.IsNormalTensor.mapStar (data.blocks_normal k)).reindexPhysical
      (Equiv.prodComm (Fin d) (Fin d))
  total_dim_le := data.total_dim_le
  ambient_coisometry := data.ambient_coisometry.map (starRingEnd ℂ)
  coisometric := by
    have hmap := congrArg (fun M ↦ M.map (starRingEnd ℂ)) data.coisometric
    simpa [Matrix.map_mul,
      Matrix.conjTranspose_map (starRingEnd ℂ) (by simp [Function.Semiconj])] using hmap
  reconstruct := by
    intro i
    rw [MPOTensor.normalizedFlattening_physicalAdjointTensor]
    have hmap := congrArg (fun M ↦ M.map (starRingEnd ℂ))
      (data.reconstruct (Equiv.prodComm (Fin d) (Fin d) i))
    have hmiddle :
        (MPTensor.toTensorFromBlocks data.weights data.blocks
          (Equiv.prodComm (Fin d) (Fin d) i)).map (starRingEnd ℂ) =
          MPTensor.toTensorFromBlocks (fun k ↦ star (data.weights k))
            (fun k ↦ Kraus.reindexPhysical (Equiv.prodComm (Fin d) (Fin d))
              (MPSTensor.mapStar (data.blocks k))) i := by
      simp only [MPTensor.toTensorFromBlocks, Kraus.reindexPhysical]
      rw [show ((Matrix.reindex finSigmaFinEquiv finSigmaFinEquiv)
          (Matrix.blockDiagonal' fun k => data.weights k •
            data.blocks k (Equiv.prodComm (Fin d) (Fin d) i))).map (starRingEnd ℂ) =
          (Matrix.reindex finSigmaFinEquiv finSigmaFinEquiv)
            ((Matrix.blockDiagonal' fun k => data.weights k •
              data.blocks k (Equiv.prodComm (Fin d) (Fin d) i)).map (starRingEnd ℂ)) by
        ext β α
        rfl]
      rw [Matrix.blockDiagonal'_map _ _ (by simp)]
      congr 2
      funext k
      ext β α
      simp [MPSTensor.mapStar, Matrix.map_apply]
    rw [Matrix.map_mul, Matrix.map_mul,
      Matrix.conjTranspose_map (starRingEnd ℂ) (by simp [Function.Semiconj]),
      hmiddle] at hmap
    exact hmap
  blocks_left_canonical := fun k ↦
    (Kraus.isTP_reindexPhysical_iff
      (Equiv.prodComm (Fin d) (Fin d)) _).2
      (MPTensor.IsLeftCanonical.mapStar (data.blocks_left_canonical k))
  blocks_fixed_point := by
    intro k
    obtain ⟨Λ, hΛpos, hΛdiag, hΛfix⟩ := data.blocks_fixed_point k
    refine ⟨Λ, hΛpos, hΛdiag, ?_⟩
    rw [Kraus.transferMap_reindexPhysical_equiv]
    rw [← MPSTensor.map_star_eq_self_of_posDef_isDiag hΛpos hΛdiag,
      MPSTensor.transferMap_mapStar, hΛfix,
      MPSTensor.map_star_eq_self_of_posDef_isDiag hΛpos hΛdiag]

/-- The transported data have the same block count. -/
@[simp] theorem physicalAdjointNormalizedFlattening_r
    (data : CanonicalFormIIData (MPOTensor.normalizedFlattening U)) :
    data.physicalAdjointNormalizedFlattening.r = data.r := rfl

/-- The transported data have the same block dimensions. -/
@[simp] theorem physicalAdjointNormalizedFlattening_dim
    (data : CanonicalFormIIData (MPOTensor.normalizedFlattening U)) :
    data.physicalAdjointNormalizedFlattening.dim = data.dim := rfl

/-- The transported weights are the conjugates of the original weights. -/
@[simp] theorem physicalAdjointNormalizedFlattening_weights
    (data : CanonicalFormIIData (MPOTensor.normalizedFlattening U)) (k : Fin data.r) :
    data.physicalAdjointNormalizedFlattening.weights k = star (data.weights k) := rfl

/-- The transported blocks are conjugated and then physically swapped. -/
@[simp] theorem physicalAdjointNormalizedFlattening_blocks
    (data : CanonicalFormIIData (MPOTensor.normalizedFlattening U)) (k : Fin data.r) :
    data.physicalAdjointNormalizedFlattening.blocks k =
      Kraus.reindexPhysical (Equiv.prodComm (Fin d) (Fin d))
        (MPSTensor.mapStar (data.blocks k)) := rfl

/-- The transported ambient coisometry is the entrywise conjugate of the original one. -/
@[simp] theorem physicalAdjointNormalizedFlattening_ambient_coisometry
    (data : CanonicalFormIIData (MPOTensor.normalizedFlattening U)) :
    data.physicalAdjointNormalizedFlattening.ambient_coisometry =
      data.ambient_coisometry.map (starRingEnd ℂ) := rfl

/-- Physical adjunction preserves full support of reduced CFII data. -/
theorem hasFullSupport_physicalAdjointNormalizedFlattening
    (data : CanonicalFormIIData (MPOTensor.normalizedFlattening U))
    (hfull : data.toCanonicalFormData.HasFullSupport) :
    data.physicalAdjointNormalizedFlattening.toCanonicalFormData.HasFullSupport := by
  change ∑ k, data.dim k = D
  exact hfull

end MPSTensor.CanonicalFormIIData

namespace MPSTensor.IsCanonicalFormII

variable {d D : ℕ} {U : MPOTensor d D}

/-- Physical adjunction preserves literal CPSV canonical form II of the normalized flattening.

The literal canonical-form-II structure is from arXiv:1606.00608, Appendix A,
lines 1054--1077. The normalization context is arXiv:1703.09188, equation `Erightleft`,
lines 271--281, and equation `eq:transfer-op`, lines 336--340. -/
theorem physicalAdjointNormalizedFlattening
    (h : MPSTensor.IsCanonicalFormII (MPOTensor.normalizedFlattening U)) :
    MPSTensor.IsCanonicalFormII
      (MPOTensor.normalizedFlattening (MPOTensor.physicalAdjointTensor U)) := by
  obtain ⟨data⟩ := h
  exact ⟨data.physicalAdjointNormalizedFlattening⟩

end MPSTensor.IsCanonicalFormII
