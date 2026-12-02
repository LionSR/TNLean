/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.MPU.CanonicalForm.MPUCanonicalForm
import TNLean.MPS.MPU.CanonicalForm.PhysicalAdjointCanonicalForm
import TNLean.MPS.MPU.Index.RepresentativeIndex
import TNLean.MPS.MPU.StandardForm.ConjugationSourceFactors
import TNLean.MPS.MPU.Symmetry.Transposition.PhysicalTransposeSourceFactors

/-!
# Canonical form and index under entrywise conjugation and physical transposition

Entrywise complex conjugation (`MPOTensor.mapStar`) conjugates every matrix entry without
permuting physical or virtual indices; physical transposition (`MPOTensor.physicalTransposeTensor`)
exchanges the two physical legs without conjugation or virtual reversal, and equals the composite
of physical adjunction and entrywise conjugation in either order.

This file mirrors `PhysicalAdjointCanonicalForm.lean` for both symmetry operations and establishes
the accompanying canonical-form, simplicity, blocking, and MPU-index identities:

* Direct transport of literal CPSV canonical-form-II data (`MPSTensor.CanonicalFormIIData.mapStar`,
  `mapStarNormalizedFlattening`, `physicalTransposeNormalizedFlattening`), their full-support
  clauses, and `MPSTensor.IsCanonicalFormII` preservation.
* Preservation of the MPU canonical form (`MPTensor.IsMPUCanonicalForm`) under entrywise
  conjugation, physical adjunction, and physical transposition.
* Preservation of `MPOTensor.IsMPU`, commutation with arbitrary-length physical blocking
  (`mapStar_blockOp`, `physicalTransposeTensor_blockOp`), unconditional preservation of
  `MPOTensor.IsMPUSimple` under entrywise conjugation, fixed-point projection lemmas for
  `MPOTensor.IsMPUCanonicalFormII`, and invariance / sign reversal of both the canonical-form-II
  and representative MPU indices (`IsMPUCanonicalFormII.index_mapStar`,
  `IsMPUCanonicalFormII.index_physicalTransposeTensor`, `IsMPU.index_mapStar`,
  `IsMPU.index_physicalTransposeTensor`).

## References

* Cirac--Pérez-García--Schuch--Verstraete, arXiv:1606.00608, Appendix A, lines 1054--1077,
  for literal canonical form II.
* Cirac--Pérez-García--Schuch--Verstraete, arXiv:1703.09188, Section II--V: canonical form
  (lines 259--281), normalized transfer operator (`eq:transfer-op`, lines 336--340), MPU index
  (`def:index` and `index-well-defined`, lines 681--704), conjugation (`prop1conj`,
  lines 1008--1033), and physical transposition (`prop:local-char-transposition`,
  lines 1258--1288).
-/

open scoped Matrix BigOperators ComplexOrder

section Helpers

private theorem coisometric_map_star {m n : ℕ} {V : Matrix (Fin m) (Fin n) ℂ}
    (hV : V * Vᴴ = 1) :
    V.map (starRingEnd ℂ) * (V.map (starRingEnd ℂ))ᴴ = 1 := by
  have hmap := congrArg (fun M ↦ M.map (starRingEnd ℂ)) hV
  simpa [Matrix.map_mul,
    Matrix.conjTranspose_map (starRingEnd ℂ) (by simp [Function.Semiconj])] using hmap

private theorem toTensorFromBlocks_map_star {α : Type*} {r : ℕ} {dim : Fin r → ℕ}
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

end Helpers

namespace MPOTensor

variable {α : Type*} [Fintype α] {D : ℕ}

omit [Fintype α] in
/-- Entrywise complex conjugation evaluated on one physical pair.
Source: arXiv:1703.09188, `prop1conj`, lines 1008--1010. -/
@[simp] theorem mapStar_apply (U : MPTensor (α × α) (Fin D)) (i j : α) :
    MPOTensor.mapStar U (i, j) = (U (i, j)).map (starRingEnd ℂ) := rfl

omit [Fintype α] in
/-- Entrywise complex conjugation is an involution on MPO tensors.
Source: arXiv:1703.09188, `prop1conj`, lines 1008--1010. -/
@[simp] theorem mapStar_mapStar (U : MPTensor (α × α) (Fin D)) :
    MPOTensor.mapStar (MPOTensor.mapStar U) = U := by
  funext ⟨i, j⟩
  ext a b
  simp [mapStar_apply, Matrix.map_apply]

omit [Fintype α] in
/-- Physical transposition equals physical adjunction of the entrywise conjugate, so entrywise
conjugation and physical adjunction commute.
Source: arXiv:1703.09188, transposition subsection, lines 1258--1267. -/
theorem physicalTransposeTensor_eq_physicalAdjointTensor_mapStar
    (U : MPTensor (α × α) (Fin D)) :
    physicalTransposeTensor U = physicalAdjointTensor (MPOTensor.mapStar U) := by
  funext ⟨i, j⟩
  ext a b
  simp [physicalTransposeTensor_apply, physicalAdjointTensor_apply, mapStar_apply,
    Matrix.map_apply]

/-- Normalized flattening of the physical transpose is obtained by exchanging the two physical
indices of the normalized flattening, with no complex conjugation.
Source: arXiv:1703.09188, `eq:transfer-op`, lines 336--340, and lines 1258--1267. -/
theorem normalizedFlattening_physicalTransposeTensor (U : MPTensor (α × α) (Fin D)) :
    normalizedFlattening (physicalTransposeTensor U) =
      Kraus.reindexPhysical (Equiv.prodComm α α) (normalizedFlattening U) := by
  funext ⟨i, j⟩
  ext a b
  simp [normalizedFlattening, Kraus.reindexPhysical, physicalTransposeTensor_apply,
    Matrix.smul_apply]

end MPOTensor

namespace MPSTensor.CanonicalFormIIData

variable {α : Type*} [Fintype α] {D : ℕ} {A : MPTensor α (Fin D)}

/-- Transport literal CPSV canonical-form-II data through entrywise complex conjugation.

The block count and dimensions are unchanged, while the weights, normal blocks, and ambient
coisometry are conjugated entrywise. Every positive-definite diagonal fixed matrix is real and
remains fixed by the conjugated transfer map.

Source: arXiv:1606.00608, Appendix A, lines 1054--1077. -/
noncomputable def mapStar (data : CanonicalFormIIData A) :
    CanonicalFormIIData (MPSTensor.mapStar A) where
  r := data.r
  dim := data.dim
  dim_pos := data.dim_pos
  weights := fun k ↦ star (data.weights k)
  weights_ne_zero := fun k ↦ star_ne_zero.mpr (data.weights_ne_zero k)
  blocks := fun k ↦ MPSTensor.mapStar (data.blocks k)
  blocks_normal := fun k ↦ (data.blocks_normal k).mapStar
  total_dim_le := data.total_dim_le
  ambient_coisometry := data.ambient_coisometry.map (starRingEnd ℂ)
  coisometric := coisometric_map_star data.coisometric
  reconstruct := by
    intro i
    have hmap := congrArg (fun M ↦ M.map (starRingEnd ℂ)) (data.reconstruct i)
    rw [Matrix.map_mul, Matrix.map_mul,
      Matrix.conjTranspose_map (starRingEnd ℂ) (by simp [Function.Semiconj]),
      toTensorFromBlocks_map_star] at hmap
    exact hmap
  blocks_left_canonical := fun k ↦ (data.blocks_left_canonical k).mapStar
  blocks_fixed_point := by
    intro k
    obtain ⟨Λ, hΛpos, hΛdiag, hΛfix⟩ := data.blocks_fixed_point k
    refine ⟨Λ, hΛpos, hΛdiag, ?_⟩
    rw [← MPSTensor.map_star_eq_self_of_posDef_isDiag hΛpos hΛdiag,
      MPSTensor.transferMap_mapStar, hΛfix,
      MPSTensor.map_star_eq_self_of_posDef_isDiag hΛpos hΛdiag]

/-- Entrywise conjugation leaves the block count of canonical-form-II data unchanged. -/
@[simp] theorem mapStar_r (data : CanonicalFormIIData A) :
    data.mapStar.r = data.r := rfl

/-- Entrywise conjugation leaves the block dimensions of canonical-form-II data unchanged. -/
@[simp] theorem mapStar_dim (data : CanonicalFormIIData A) :
    data.mapStar.dim = data.dim := rfl

/-- Entrywise conjugation conjugates the weights of canonical-form-II data. -/
@[simp] theorem mapStar_weights (data : CanonicalFormIIData A) (k : Fin data.r) :
    data.mapStar.weights k = star (data.weights k) := rfl

/-- Entrywise conjugation conjugates each block of canonical-form-II data. -/
@[simp] theorem mapStar_blocks (data : CanonicalFormIIData A) (k : Fin data.r) :
    data.mapStar.blocks k = MPSTensor.mapStar (data.blocks k) := rfl

/-- Entrywise conjugation conjugates the ambient coisometry of canonical-form-II data. -/
@[simp] theorem mapStar_ambient_coisometry (data : CanonicalFormIIData A) :
    data.mapStar.ambient_coisometry = data.ambient_coisometry.map (starRingEnd ℂ) := rfl

/-- Entrywise complex conjugation preserves full support of canonical-form-II data. -/
theorem hasFullSupport_mapStar (data : CanonicalFormIIData A)
    (hfull : data.toCanonicalFormData.HasFullSupport) :
    data.mapStar.toCanonicalFormData.HasFullSupport := by
  change ∑ k, data.dim k = D
  exact hfull

variable {U : MPTensor (α × α) (Fin D)}

/-- Transport literal CPSV canonical-form-II data of a normalized MPO flattening through
entrywise complex conjugation, without cast transport.

Source: arXiv:1606.00608, Appendix A, lines 1054--1077; arXiv:1703.09188, `Erightleft`,
lines 271--281, `eq:transfer-op`, lines 336--340, and `prop1conj`, lines 1030--1033. -/
noncomputable def mapStarNormalizedFlattening
    (data : CanonicalFormIIData (MPOTensor.normalizedFlattening U)) :
    CanonicalFormIIData (MPOTensor.normalizedFlattening (MPOTensor.mapStar U)) where
  r := data.r
  dim := data.dim
  dim_pos := data.dim_pos
  weights := fun k ↦ star (data.weights k)
  weights_ne_zero := fun k ↦ star_ne_zero.mpr (data.weights_ne_zero k)
  blocks := fun k ↦ MPSTensor.mapStar (data.blocks k)
  blocks_normal := fun k ↦ (data.blocks_normal k).mapStar
  total_dim_le := data.total_dim_le
  ambient_coisometry := data.ambient_coisometry.map (starRingEnd ℂ)
  coisometric := coisometric_map_star data.coisometric
  reconstruct := by
    intro i
    rw [MPOTensor.normalizedFlattening_mapStar]
    exact data.mapStar.reconstruct i
  blocks_left_canonical := fun k ↦ (data.blocks_left_canonical k).mapStar
  blocks_fixed_point := data.mapStar.blocks_fixed_point

/-- The conjugated normalized-flattening CFII data have the same block count. -/
@[simp] theorem mapStarNormalizedFlattening_r
    (data : CanonicalFormIIData (MPOTensor.normalizedFlattening U)) :
    data.mapStarNormalizedFlattening.r = data.r := rfl

/-- The conjugated normalized-flattening CFII data have the same block dimensions. -/
@[simp] theorem mapStarNormalizedFlattening_dim
    (data : CanonicalFormIIData (MPOTensor.normalizedFlattening U)) :
    data.mapStarNormalizedFlattening.dim = data.dim := rfl

/-- The conjugated normalized-flattening CFII data conjugate every weight. -/
@[simp] theorem mapStarNormalizedFlattening_weights
    (data : CanonicalFormIIData (MPOTensor.normalizedFlattening U)) (k : Fin data.r) :
    data.mapStarNormalizedFlattening.weights k = star (data.weights k) := rfl

/-- The conjugated normalized-flattening CFII data conjugate every normal block. -/
@[simp] theorem mapStarNormalizedFlattening_blocks
    (data : CanonicalFormIIData (MPOTensor.normalizedFlattening U)) (k : Fin data.r) :
    data.mapStarNormalizedFlattening.blocks k = MPSTensor.mapStar (data.blocks k) := rfl

/-- The conjugated normalized-flattening CFII data conjugate the ambient coisometry. -/
@[simp] theorem mapStarNormalizedFlattening_ambient_coisometry
    (data : CanonicalFormIIData (MPOTensor.normalizedFlattening U)) :
    data.mapStarNormalizedFlattening.ambient_coisometry =
      data.ambient_coisometry.map (starRingEnd ℂ) := rfl

/-- Entrywise conjugation preserves full support of normalized-flattening CFII data. -/
theorem hasFullSupport_mapStarNormalizedFlattening
    (data : CanonicalFormIIData (MPOTensor.normalizedFlattening U))
    (hfull : data.toCanonicalFormData.HasFullSupport) :
    data.mapStarNormalizedFlattening.toCanonicalFormData.HasFullSupport := by
  change ∑ k, data.dim k = D
  exact hfull

/-- Transport literal CPSV canonical-form-II data of a normalized MPO flattening through
physical transposition.

The block count, dimensions, weights, ambient coisometry, and block fixed matrices are all
unchanged; each normal block is physically reindexed by exchanging the pair coordinates.

Source: arXiv:1606.00608, Appendix A, lines 1054--1077; arXiv:1703.09188, `Erightleft`,
lines 271--281, and transposition subsection, lines 1258--1288. -/
noncomputable def physicalTransposeNormalizedFlattening
    (data : CanonicalFormIIData (MPOTensor.normalizedFlattening U)) :
    CanonicalFormIIData
      (MPOTensor.normalizedFlattening (MPOTensor.physicalTransposeTensor U)) where
  r := data.r
  dim := data.dim
  dim_pos := data.dim_pos
  weights := data.weights
  weights_ne_zero := data.weights_ne_zero
  blocks := fun k ↦ Kraus.reindexPhysical (Equiv.prodComm α α) (data.blocks k)
  blocks_normal := fun k ↦ (data.blocks_normal k).reindexPhysical (Equiv.prodComm α α)
  total_dim_le := data.total_dim_le
  ambient_coisometry := data.ambient_coisometry
  coisometric := data.coisometric
  reconstruct := by
    intro i
    rw [MPOTensor.normalizedFlattening_physicalTransposeTensor]
    exact (data.reindexPhysical (Equiv.prodComm α α)).reconstruct i
  blocks_left_canonical := (data.reindexPhysical (Equiv.prodComm α α)).blocks_left_canonical
  blocks_fixed_point := (data.reindexPhysical (Equiv.prodComm α α)).blocks_fixed_point

/-- The transposed normalized-flattening CFII data have the same block count. -/
@[simp] theorem physicalTransposeNormalizedFlattening_r
    (data : CanonicalFormIIData (MPOTensor.normalizedFlattening U)) :
    data.physicalTransposeNormalizedFlattening.r = data.r := rfl

/-- The transposed normalized-flattening CFII data have the same block dimensions. -/
@[simp] theorem physicalTransposeNormalizedFlattening_dim
    (data : CanonicalFormIIData (MPOTensor.normalizedFlattening U)) :
    data.physicalTransposeNormalizedFlattening.dim = data.dim := rfl

/-- The transposed normalized-flattening CFII data keep the same weights. -/
@[simp] theorem physicalTransposeNormalizedFlattening_weights
    (data : CanonicalFormIIData (MPOTensor.normalizedFlattening U)) (k : Fin data.r) :
    data.physicalTransposeNormalizedFlattening.weights k = data.weights k := rfl

/-- The transposed normalized-flattening CFII data swap the physical legs of each block. -/
@[simp] theorem physicalTransposeNormalizedFlattening_blocks
    (data : CanonicalFormIIData (MPOTensor.normalizedFlattening U)) (k : Fin data.r) :
    data.physicalTransposeNormalizedFlattening.blocks k =
      Kraus.reindexPhysical (Equiv.prodComm α α) (data.blocks k) := rfl

/-- The transposed normalized-flattening CFII data keep the same ambient coisometry. -/
@[simp] theorem physicalTransposeNormalizedFlattening_ambient_coisometry
    (data : CanonicalFormIIData (MPOTensor.normalizedFlattening U)) :
    data.physicalTransposeNormalizedFlattening.ambient_coisometry =
      data.ambient_coisometry := rfl

/-- Physical transposition preserves full support of normalized-flattening CFII data. -/
theorem hasFullSupport_physicalTransposeNormalizedFlattening
    (data : CanonicalFormIIData (MPOTensor.normalizedFlattening U))
    (hfull : data.toCanonicalFormData.HasFullSupport) :
    data.physicalTransposeNormalizedFlattening.toCanonicalFormData.HasFullSupport := by
  change ∑ k, data.dim k = D
  exact hfull

end MPSTensor.CanonicalFormIIData

namespace MPSTensor.IsCanonicalFormII

variable {α : Type*} [Fintype α] {D : ℕ} {A : MPTensor α (Fin D)}
  {U : MPTensor (α × α) (Fin D)}

/-- Entrywise complex conjugation preserves literal CPSV canonical form II.
Source: arXiv:1606.00608, Appendix A, lines 1054--1077. -/
theorem mapStar (h : MPSTensor.IsCanonicalFormII A) :
    MPSTensor.IsCanonicalFormII (MPSTensor.mapStar A) := by
  obtain ⟨data⟩ := h
  exact ⟨data.mapStar⟩

/-- Literal CPSV canonical form II is invariant under entrywise complex conjugation. -/
theorem mapStar_iff :
    MPSTensor.IsCanonicalFormII (MPSTensor.mapStar A) ↔ MPSTensor.IsCanonicalFormII A := by
  refine ⟨fun h ↦ ?_, IsCanonicalFormII.mapStar⟩
  simpa only [MPSTensor.mapStar_mapStar] using h.mapStar

/-- Entrywise complex conjugation preserves literal CPSV canonical form II of the normalized
flattening.
Source: arXiv:1606.00608, Appendix A, lines 1054--1077; arXiv:1703.09188, lines 271--281 and
1030--1033. -/
theorem mapStarNormalizedFlattening
    (h : MPSTensor.IsCanonicalFormII (MPOTensor.normalizedFlattening U)) :
    MPSTensor.IsCanonicalFormII
      (MPOTensor.normalizedFlattening (MPOTensor.mapStar U)) := by
  obtain ⟨data⟩ := h
  exact ⟨data.mapStarNormalizedFlattening⟩

/-- Physical transposition preserves literal CPSV canonical form II of the normalized flattening.
Source: arXiv:1606.00608, Appendix A, lines 1054--1077; arXiv:1703.09188, lines 271--281 and
1258--1288. -/
theorem physicalTransposeNormalizedFlattening
    (h : MPSTensor.IsCanonicalFormII (MPOTensor.normalizedFlattening U)) :
    MPSTensor.IsCanonicalFormII
      (MPOTensor.normalizedFlattening (MPOTensor.physicalTransposeTensor U)) := by
  obtain ⟨data⟩ := h
  exact ⟨data.physicalTransposeNormalizedFlattening⟩

end MPSTensor.IsCanonicalFormII

namespace MPTensor

variable {α : Type*} [Fintype α] {D : ℕ} {A : MPTensor α (Fin D)}

/-- Entrywise complex conjugation preserves irreducible spectral-radius-one canonical blocks.
Source: arXiv:1703.09188, lines 259--267. -/
theorem IsMPUCanonicalBlock.mapStar (hA : IsMPUCanonicalBlock A) :
    IsMPUCanonicalBlock (MPSTensor.mapStar A) where
  irreducible := hA.irreducible.mapStar
  spectral_radius_one := by
    rw [MPSTensor.transferMap_mapStar_eq_entrywiseConjTransport,
      spectralRadius_entrywiseConjTransport]
    exact hA.spectral_radius_one

/-- Entrywise complex conjugation transports MPU canonical-form data, preserving full ambient
support.
Source: arXiv:1703.09188, lines 259--267. -/
noncomputable def MPUCanonicalFormData.mapStar (data : MPUCanonicalFormData A) :
    MPUCanonicalFormData (MPSTensor.mapStar A) where
  r := data.r
  dim := data.dim
  dim_pos := data.dim_pos
  weights := fun k ↦ star (data.weights k)
  weights_ne_zero := fun k ↦ star_ne_zero.mpr (data.weights_ne_zero k)
  blocks := fun k ↦ MPSTensor.mapStar (data.blocks k)
  blocks_canonical := fun k ↦ (data.blocks_canonical k).mapStar
  total_dim_eq := data.total_dim_eq
  ambient_coisometry := data.ambient_coisometry.map (starRingEnd ℂ)
  coisometric := coisometric_map_star data.coisometric
  reconstruct := by
    intro i
    have hmap := congrArg (fun M ↦ M.map (starRingEnd ℂ)) (data.reconstruct i)
    rw [Matrix.map_mul, Matrix.map_mul,
      Matrix.conjTranspose_map (starRingEnd ℂ) (by simp [Function.Semiconj]),
      toTensorFromBlocks_map_star] at hmap
    exact hmap

/-- The MPU canonical form is invariant under entrywise complex conjugation.
Source: arXiv:1703.09188, lines 259--267. -/
theorem isMPUCanonicalForm_mapStar_iff :
    IsMPUCanonicalForm (MPSTensor.mapStar A) ↔ IsMPUCanonicalForm A := by
  refine ⟨fun ⟨data⟩ ↦ ?_, fun ⟨data⟩ ↦ ⟨data.mapStar⟩⟩
  rw [← MPSTensor.mapStar_mapStar A]
  exact ⟨data.mapStar⟩

end MPTensor

namespace MPOTensor

variable {α : Type*} [Fintype α] {D : ℕ}

/-- The MPU canonical form is invariant under physical adjunction.
Source: arXiv:1703.09188, lines 259--267 and time-reversal discussion, lines 1196--1207. -/
theorem isMPUCanonicalForm_physicalAdjointTensor_iff (U : MPTensor (α × α) (Fin D)) :
    MPTensor.IsMPUCanonicalForm (physicalAdjointTensor U) ↔
      MPTensor.IsMPUCanonicalForm U := by
  have heq : physicalAdjointTensor U =
      Kraus.reindexPhysical (Equiv.prodComm α α) (MPSTensor.mapStar U) := by
    funext ⟨i, j⟩
    ext a b
    rfl
  rw [heq, MPTensor.isMPUCanonicalForm_reindexPhysical_iff,
    MPTensor.isMPUCanonicalForm_mapStar_iff]

/-- The MPU canonical form is invariant under physical transposition.
Source: arXiv:1703.09188, lines 259--267 and transposition subsection, lines 1258--1267. -/
theorem isMPUCanonicalForm_physicalTransposeTensor_iff (U : MPTensor (α × α) (Fin D)) :
    MPTensor.IsMPUCanonicalForm (physicalTransposeTensor U) ↔
      MPTensor.IsMPUCanonicalForm U := by
  have heq : physicalTransposeTensor U = Kraus.reindexPhysical (Equiv.prodComm α α) U := by
    funext ⟨i, j⟩
    simp [Kraus.reindexPhysical]
  rw [heq, MPTensor.isMPUCanonicalForm_reindexPhysical_iff]

/-- Entrywise complex conjugation preserves the matrix product unitary condition.
Source: arXiv:1703.09188, `prop1conj`, lines 1008--1012. -/
theorem IsMPU.mapStar [DecidableEq α] {U : MPTensor (α × α) (Fin D)} (hU : IsMPU U) :
    IsMPU (MPOTensor.mapStar U) := by
  intro N hN
  rw [mpo_map_star]
  exact Matrix.map_star_mem_unitaryGroup_iff.mpr (hU N hN)

/-- Physical transposition preserves the matrix product unitary condition.
Source: arXiv:1703.09188, transposition subsection, lines 1258--1267. -/
theorem IsMPU.physicalTransposeTensor [DecidableEq α] {U : MPTensor (α × α) (Fin D)}
    (hU : IsMPU U) : IsMPU (physicalTransposeTensor U) :=
  hU.physicalAdjointTensor.mapStar

omit [Fintype α] in
/-- Operator blocking commutes with entrywise complex conjugation at every length `L`.
Source: arXiv:1703.09188, `blocking`, lines 297--305, and `prop1conj`, lines 1008--1012. -/
theorem mapStar_blockOp (U : MPTensor (α × α) (Fin D)) (L : ℕ) :
    MPOTensor.mapStar (U.blockOp L) = (MPOTensor.mapStar U).blockOp L := by
  funext ⟨σ, τ⟩
  exact (MPSTensor.evalWord_mapStar U (List.ofFn fun k ↦ (σ k, τ k))).symm

omit [Fintype α] in
/-- Operator blocking commutes with physical transposition at every length `L`.
Source: arXiv:1703.09188, `blocking`, lines 297--305, and transposition subsection,
lines 1258--1267. -/
theorem physicalTransposeTensor_blockOp (U : MPTensor (α × α) (Fin D)) (L : ℕ) :
    physicalTransposeTensor (U.blockOp L) = (physicalTransposeTensor U).blockOp L := by
  rw [physicalTransposeTensor, physicalTransposeTensor, physicalAdjointTensor_blockOp,
    mapStar_blockOp]

/-- The double layer of the entrywise conjugate is the entrywise conjugate of the double layer.
Source: arXiv:1703.09188, Definition III.2, lines 363--374, and `prop1conj`, lines 1008--1012. -/
theorem doubleLayerTensor_mapStar (U : MPTensor (α × α) (Fin D)) (i k : α) :
    doubleLayerTensor (MPOTensor.mapStar U) (i, k) =
      (doubleLayerTensor U (i, k)).map (starRingEnd ℂ) := by
  ext x y
  simp [doubleLayerTensor_apply, Matrix.submatrix_apply, Matrix.sum_apply,
    Matrix.kroneckerMap_apply, physicalAdjointTensor_apply, mapStar_apply,
    Matrix.map_apply, map_sum, map_mul]

/-- Entrywise complex conjugation preserves MPU simplicity unconditionally, by conjugating both
boundary witness vectors.
Source: arXiv:1703.09188, Definition III.2, lines 363--374, and `prop1conj`, lines 1008--1012. -/
theorem IsMPUSimple.mapStar [DecidableEq α] {U : MPTensor (α × α) (Fin D)}
    (hU : IsMPUSimple U) : IsMPUSimple (MPOTensor.mapStar U) := by
  obtain ⟨a, b, h₁, h₂⟩ := hU
  refine ⟨fun x ↦ star (a x), fun x ↦ star (b x), ?_, ?_⟩
  · intro i j
    have hc := congrArg (starRingEnd ℂ) (h₁ i j)
    have hite : starRingEnd ℂ (if i = j then (1 : ℂ) else 0) = if i = j then 1 else 0 := by
      split_ifs <;> simp
    rw [hite] at hc
    rw [← hc, doubleLayerTensor_mapStar]
    simp [dotProduct, Matrix.mulVec, Matrix.map_apply, map_sum, map_mul]
  · intro i j k l
    have hc := congrArg (fun M ↦ M.map (starRingEnd ℂ)) (h₂ i j k l)
    have hvec : (Matrix.vecMulVec b a).map (starRingEnd ℂ) =
        Matrix.vecMulVec (fun x ↦ star (b x)) (fun x ↦ star (a x)) := by
      ext x y
      simp [Matrix.vecMulVec_apply, Matrix.map_apply]
    simpa only [doubleLayerTensor_mapStar, Matrix.map_mul, hvec] using hc

/-- MPU simplicity is invariant under entrywise complex conjugation. -/
theorem isMPUSimple_mapStar_iff [DecidableEq α] (U : MPTensor (α × α) (Fin D)) :
    IsMPUSimple (MPOTensor.mapStar U) ↔ IsMPUSimple U := by
  refine ⟨fun h ↦ ?_, IsMPUSimple.mapStar⟩
  simpa only [mapStar_mapStar] using h.mapStar

/-- For an MPU in canonical form II, simplicity is invariant under physical transposition.
Source: arXiv:1703.09188, `ThmFund1`, lines 563--601, and lines 1258--1288. -/
theorem IsMPUCanonicalFormII.isMPUSimple_physicalTransposeTensor_iff [DecidableEq α]
    {U : MPTensor (α × α) (Fin D)} (hU : IsMPUCanonicalFormII U) :
    IsMPUSimple (MPOTensor.physicalTransposeTensor U) ↔ IsMPUSimple U := by
  refine ⟨fun h ↦ ?_, hU.isMPUSimple_physicalTransposeTensor⟩
  simpa only [physicalTransposeTensor_physicalTransposeTensor] using
    hU.physicalTransposeTensor.isMPUSimple_physicalTransposeTensor h

/-- Entrywise conjugation leaves the right source-cut rank unchanged.
Source: arXiv:1703.09188, lines 1008--1012. -/
@[simp] theorem rightRank_mapStar (U : MPTensor (α × α) (Fin D)) :
    r[MPOTensor.mapStar U] = r[U] :=
  (source_ranks_mapStar U).1

/-- Entrywise conjugation leaves the left source-cut rank unchanged.
Source: arXiv:1703.09188, lines 1008--1012. -/
@[simp] theorem leftRank_mapStar (U : MPTensor (α × α) (Fin D)) :
    ℓ[MPOTensor.mapStar U] = ℓ[U] :=
  (source_ranks_mapStar U).2

/-- Physical transposition exchanges the right source-cut rank with the left source-cut rank.
Source: arXiv:1703.09188, lines 1258--1264. -/
@[simp] theorem rightRank_physicalTransposeTensor (U : MPTensor (α × α) (Fin D)) :
    r[physicalTransposeTensor U] = ℓ[U] :=
  (source_ranks_physicalTransposeTensor U).1

/-- Physical transposition exchanges the left source-cut rank with the right source-cut rank.
Source: arXiv:1703.09188, lines 1258--1264. -/
@[simp] theorem leftRank_physicalTransposeTensor (U : MPTensor (α × α) (Fin D)) :
    ℓ[physicalTransposeTensor U] = r[U] :=
  (source_ranks_physicalTransposeTensor U).2

/-- Physical adjunction preserves the recorded real diagonal fixed matrix `ρ`. -/
@[simp] theorem IsMPUCanonicalFormII.rho_physicalAdjointTensor [DecidableEq α]
    {U : MPTensor (α × α) (Fin D)} (hU : IsMPUCanonicalFormII U) :
    hU.physicalAdjointTensor.ρ = hU.ρ := rfl

/-- Entrywise conjugation preserves the recorded real diagonal fixed matrix `ρ`. -/
@[simp] theorem IsMPUCanonicalFormII.rho_mapStar [DecidableEq α]
    {U : MPTensor (α × α) (Fin D)} (hU : IsMPUCanonicalFormII U) :
    hU.mapStar.ρ = hU.ρ := rfl

/-- Physical transposition preserves the recorded real diagonal fixed matrix `ρ`. -/
@[simp] theorem IsMPUCanonicalFormII.rho_physicalTransposeTensor [DecidableEq α]
    {U : MPTensor (α × α) (Fin D)} (hU : IsMPUCanonicalFormII U) :
    hU.physicalTransposeTensor.ρ = hU.ρ := rfl

/-- Entrywise complex conjugation preserves the canonical-form-II MPU index.
Source: arXiv:1703.09188, `def:index`, lines 681--704, and `prop1conj`, lines 1008--1012. -/
theorem IsMPUCanonicalFormII.index_mapStar [DecidableEq α]
    {U : MPTensor (α × α) (Fin D)} (hU : IsMPUCanonicalFormII U) :
    hU.mapStar.index = hU.index := by
  obtain ⟨k, hk, _, hS, _⟩ := hU.exists_sourceV_blockOp_isIsometry
  have hSc : IsMPUSimple ((MPOTensor.mapStar U).blockOp k) := by
    rw [← mapStar_blockOp]
    exact hS.mapStar
  rw [hU.mapStar.index_eq_logb_of_isMPUSimple_blockOp hk hSc,
    hU.index_eq_logb_of_isMPUSimple_blockOp hk hS,
    ← mapStar_blockOp, rightRank_mapStar, leftRank_mapStar]

/-- Physical transposition reverses the sign of the canonical-form-II MPU index.
Source: arXiv:1703.09188, `def:index`, lines 681--704, and transposition subsection,
lines 1258--1264. -/
theorem IsMPUCanonicalFormII.index_physicalTransposeTensor [DecidableEq α]
    {U : MPTensor (α × α) (Fin D)} (hU : IsMPUCanonicalFormII U) :
    hU.physicalTransposeTensor.index = -hU.index := by
  change hU.physicalAdjointTensor.mapStar.index = -hU.index
  rw [hU.physicalAdjointTensor.index_mapStar, hU.index_physicalAdjointTensor]

/-- Entrywise complex conjugation preserves the representative-defined MPU index of every
positive-dimensional MPU.
Source: arXiv:1703.09188, `def:index`, lines 681--704, and `prop1conj`, lines 1008--1012. -/
theorem IsMPU.index_mapStar [DecidableEq α] [Nonempty α] [NeZero D]
    {U : MPTensor (α × α) (Fin D)} (hU : IsMPU U) :
    hU.mapStar.index = hU.index := by
  obtain ⟨Dred, _, Ured, hred, _, hMpo⟩ := hU.exists_reduced_cfii_representative
  calc
    hU.mapStar.index = hred.mapStar.index := by
      apply hU.mapStar.index_eq_canonical_representative
      intro N hN
      rw [mpo_map_star, mpo_map_star, hMpo N hN]
    _ = hred.index := hred.index_mapStar
    _ = hU.index := (hU.index_eq_canonical_representative hred hMpo).symm

/-- Physical transposition reverses the sign of the representative-defined MPU index of every
positive-dimensional MPU.
Source: arXiv:1703.09188, `def:index`, lines 681--704, and transposition subsection,
lines 1258--1264. -/
theorem IsMPU.index_physicalTransposeTensor [DecidableEq α] [Nonempty α] [NeZero D]
    {U : MPTensor (α × α) (Fin D)} (hU : IsMPU U) :
    hU.physicalTransposeTensor.index = -hU.index :=
  (hU.physicalAdjointTensor.index_mapStar).trans hU.index_physicalAdjointTensor

end MPOTensor
