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

variable {α : Type*} [Fintype α] {D : ℕ}

/-- The normalized tensor of the physical adjoint is obtained by applying entrywise complex
conjugation to every virtual matrix entry and exchanging the two physical indices of the pair
alphabet. -/
theorem normalizedFlattening_physicalAdjointTensor (U : MPTensor (α × α) (Fin D)) :
    normalizedFlattening (physicalAdjointTensor U) =
      Kraus.reindexPhysical (Equiv.prodComm α α)
        (MPSTensor.mapStar (normalizedFlattening U)) := by
  funext ⟨i, j⟩
  ext β γ
  simp [normalizedFlattening, Kraus.reindexPhysical, MPSTensor.mapStar,
    Matrix.smul_apply, Matrix.map_apply, RCLike.star_def]

end MPOTensor

namespace MPSTensor

/-- Entrywise complex conjugation preserves the coisometry condition `V * Vᴴ = 1`. -/
theorem coisometric_map_star {m n : ℕ} {V : Matrix (Fin m) (Fin n) ℂ}
    (hV : V * Vᴴ = 1) :
    V.map (starRingEnd ℂ) * (V.map (starRingEnd ℂ))ᴴ = 1 := by
  have hmap := congrArg (fun M ↦ M.map (starRingEnd ℂ)) hV
  simpa [Matrix.map_mul,
    Matrix.conjTranspose_map (starRingEnd ℂ) (by simp [Function.Semiconj])] using hmap

end MPSTensor

namespace MPTensor

/-- Entrywise complex conjugation distributes through block-diagonal MPS assembly
`MPTensor.toTensorFromBlocks`. -/
theorem toTensorFromBlocks_map_star {α : Type*} {r : ℕ} {dim : Fin r → ℕ}
    (weights : Fin r → ℂ) (blocks : ∀ k, MPTensor α (Fin (dim k))) (i : α) :
    (MPTensor.toTensorFromBlocks weights blocks i).map (starRingEnd ℂ) =
      MPTensor.toTensorFromBlocks (fun k ↦ star (weights k))
        (fun k ↦ MPSTensor.mapStar (blocks k)) i := by
  simp only [MPTensor.toTensorFromBlocks]
  rw [show ((Matrix.reindex finSigmaFinEquiv finSigmaFinEquiv)
      (Matrix.blockDiagonal' fun k ↦ weights k • blocks k i)).map (starRingEnd ℂ) =
      (Matrix.reindex finSigmaFinEquiv finSigmaFinEquiv)
        ((Matrix.blockDiagonal' fun k ↦ weights k • blocks k i).map (starRingEnd ℂ)) by
    ext β γ
    rfl]
  rw [Matrix.blockDiagonal'_map _ _ (by simp)]
  congr 2
  funext k
  ext β γ
  simp [MPSTensor.mapStar, Matrix.map_apply]

end MPTensor

namespace MPSTensor.CanonicalFormIIData

variable {α : Type*} [Fintype α] {D : ℕ} {U : MPTensor (α × α) (Fin D)}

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
  blocks := fun k ↦ Kraus.reindexPhysical (Equiv.prodComm α α)
    (MPSTensor.mapStar (data.blocks k))
  blocks_normal := fun k ↦
    (MPTensor.IsNormalTensor.mapStar (data.blocks_normal k)).reindexPhysical
      (Equiv.prodComm α α)
  total_dim_le := data.total_dim_le
  ambient_coisometry := data.ambient_coisometry.map (starRingEnd ℂ)
  coisometric := MPSTensor.coisometric_map_star data.coisometric
  reconstruct := by
    intro i
    rw [MPOTensor.normalizedFlattening_physicalAdjointTensor]
    have hmap := congrArg (fun M ↦ M.map (starRingEnd ℂ))
      (data.reconstruct (Equiv.prodComm α α i))
    have hmiddle :
        (MPTensor.toTensorFromBlocks data.weights data.blocks
          (Equiv.prodComm α α i)).map (starRingEnd ℂ) =
          MPTensor.toTensorFromBlocks (fun k ↦ star (data.weights k))
            (fun k ↦ Kraus.reindexPhysical (Equiv.prodComm α α)
              (MPSTensor.mapStar (data.blocks k))) i :=
      MPTensor.toTensorFromBlocks_map_star data.weights data.blocks (Equiv.prodComm α α i)
    rw [Matrix.map_mul, Matrix.map_mul,
      Matrix.conjTranspose_map (starRingEnd ℂ) (by simp [Function.Semiconj]),
      hmiddle] at hmap
    exact hmap
  blocks_left_canonical := fun k ↦
    (Kraus.isTP_reindexPhysical_iff
      (Equiv.prodComm α α) _).2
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
      Kraus.reindexPhysical (Equiv.prodComm α α)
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

variable {α : Type*} [Fintype α] {D : ℕ} {U : MPTensor (α × α) (Fin D)}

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
