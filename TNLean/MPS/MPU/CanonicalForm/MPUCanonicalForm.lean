/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.CanonicalForm.SimpleMPU.FullSupport
import TNLean.MPS.CanonicalForm.NormalBlocks.ProjectorClosureSpectral
import TNLean.MPS.CanonicalForm.RetainedBlockReconstruction
import TNLean.MPS.CanonicalForm.Definitions
import TNLean.MPS.MPU.CanonicalForm.VirtualSandwich
import TNLean.MPS.Operator.Periodic.BondSimilarity
import TNLean.MPS.Tensor.Gauge.TPGauge
import TNLean.MPS.CanonicalForm.NormalBlocks.NormalTensorGauge
import TNLean.MPS.CanonicalForm.NormalBlocks.IrreducibleDecomposition

/-!
# Canonical form for matrix product unitaries

This file records the canonical form used by arXiv:1703.09188, lines 259--267.
Unlike the stronger CPSV normal-block canonical form, it permits irreducible
periodic blocks. The retained blocks occupy the entire ambient bond space.

**Local fix (nonzero canonical weights and full support):** Every listed block
has nonzero weight, and the retained dimensions sum to the ambient bond
dimension. See `docs/paper-gaps/mpu_canonical_form_nonzero_weights.tex` and
`docs/paper-gaps/mpu_canonical_form_full_support.tex`.

## Main definitions

* `MPTensor.IsMPUCanonicalBlock`: irreducibility and transfer spectral radius one.
* `MPTensor.MPUCanonicalFormData`: a weighted retained-block reconstruction.
* `MPTensor.IsMPUCanonicalForm`: existence of such reconstruction data.
* `MPTensor.isMPUCanonicalForm_reindexPhysical_iff`: the canonical form is invariant under a
  bijective relabelling of the physical alphabet.
* `MPOTensor.exists_canonicalFormII_positiveGauge`,
  `MPOTensor.IsMPU.exists_gauge_isMPUCanonicalFormII_of_isMPUCanonicalForm`: positive gauges and
  canonical representatives of normal MPUs.

## Canonical form from canonical form II

An MPU tensor in canonical form II is in canonical form. Canonical form II
writes the normalized flattening `d^{-1/2} U` as a weighted retained-block
reconstruction with normal blocks; a normal block is irreducible and has
transfer spectral radius one, so the same blocks, with weights multiplied by
`d^{1/2}`, give canonical-form data for `U` itself on the pair alphabet.

### Main results

* `MPOTensor.IsMPUCanonicalFormII.isMPUCanonicalForm`: canonical form II implies
  canonical form.

### References

* Cirac--Perez-Garcia--Schuch--Verstraete, arXiv:1703.09188, canonical form,
  lines 259--267, and canonical form II, lines 269--281 and 344--356.
-/

open MPTensor

section MPUCanonicalForm

section

open scoped Matrix BigOperators Matrix.Norms.Operator ComplexOrder MatrixOrder Kraus

namespace MPTensor

universe u v

/-- A canonical block for an MPU endpoint is irreducible and has transfer
spectral radius one. Peripheral eigenvalues other than one are allowed.

Source: arXiv:1703.09188, lines 259--267. -/
structure IsMPUCanonicalBlock {α : Type u} {β : Type v} [Fintype α] [Fintype β] [DecidableEq β]
    (A : MPTensor α β) : Prop where
  /-- The block admits no nontrivial invariant orthogonal projection. -/
  irreducible : Kraus.IsIrreducibleFamily A
  /-- The block transfer map has spectral radius one. -/
  spectral_radius_one :
    spectralRadius ℂ
      ((Module.End.toContinuousLinearMap (Matrix β β ℂ)) (Kraus.transferMap A)) = 1

/-- Witness data for the MPU canonical form, using irreducible
spectral-radius-one blocks and an exact coisometric retained-block
reconstruction in the ambient bond space.

Source: arXiv:1703.09188, lines 259--267. -/
structure MPUCanonicalFormData {α : Type u} [Fintype α] {D : ℕ} (A : MPTensor α (Fin D))
    extends RetainedBlockReconstructionData A where
  /-- Every retained block is irreducible and has transfer spectral radius one. -/
  blocks_canonical : ∀ k, IsMPUCanonicalBlock (blocks k)
  /-- The retained blocks fill the ambient bond space.

  Source: arXiv:1703.09188, canonical form, lines 259--265. -/
  total_dim_eq : ∑ k : Fin r, dim k = D

/-- An MPS tensor is in MPU canonical form when it has an exact retained-block
reconstruction whose blocks are irreducible and transfer-normalized.

Source: arXiv:1703.09188, lines 259--267. -/
def IsMPUCanonicalForm {α : Type u} [Fintype α] {D : ℕ} (A : MPTensor α (Fin D)) : Prop :=
  Nonempty (MPUCanonicalFormData A)

/-- Relabel the physical alphabet in MPU canonical-form data. The retained dimensions, weights
and ambient coisometry are unchanged; each block is relabelled, which leaves its
irreducibility and its transfer map unchanged.

Source: arXiv:1703.09188, lines 259--267. -/
noncomputable def MPUCanonicalFormData.reindexPhysical {α₁ α₂ : Type*} [Fintype α₁]
    [Fintype α₂] {D : ℕ} {A : MPTensor α₂ (Fin D)} (data : MPUCanonicalFormData A)
    (e : α₁ ≃ α₂) : MPUCanonicalFormData (Kraus.reindexPhysical e A) where
  r := data.r
  dim := data.dim
  dim_pos := data.dim_pos
  weights := data.weights
  weights_ne_zero := data.weights_ne_zero
  blocks := fun k ↦ Kraus.reindexPhysical e (data.blocks k)
  blocks_canonical := fun k ↦
    ⟨(Kraus.isIrreducibleFamily_reindexPhysical_equiv e _).2
        (data.blocks_canonical k).irreducible, by
      rw [Kraus.transferMap_reindexPhysical_equiv]
      exact (data.blocks_canonical k).spectral_radius_one⟩
  total_dim_eq := data.total_dim_eq
  ambient_coisometry := data.ambient_coisometry
  coisometric := data.coisometric
  reconstruct := by
    intro i
    simpa [Kraus.reindexPhysical, toTensorFromBlocks] using data.reconstruct (e i)

/-- Relabelling along an equivalence and back recovers the tensor. -/
theorem reindexPhysical_reindexPhysical_symm {α₁ α₂ : Type*} {D : ℕ} (e : α₁ ≃ α₂)
    (A : MPTensor α₂ (Fin D)) :
    Kraus.reindexPhysical e.symm (Kraus.reindexPhysical e A) = A := by
  funext i
  simp [Kraus.reindexPhysical]

/-- Relabelling back along an equivalence and then forward recovers the tensor. -/
theorem reindexPhysical_symm_reindexPhysical {α₁ α₂ : Type*} {D : ℕ} (e : α₁ ≃ α₂)
    (A : MPTensor α₁ (Fin D)) :
    Kraus.reindexPhysical e (Kraus.reindexPhysical e.symm A) = A := by
  funext i
  simp [Kraus.reindexPhysical]

/-- A bijective relabelling of the physical alphabet preserves the MPU canonical form.

Source: arXiv:1703.09188, lines 259--267. -/
theorem isMPUCanonicalForm_reindexPhysical_iff {α₁ α₂ : Type*} [Fintype α₁] [Fintype α₂]
    {D : ℕ} {A : MPTensor α₂ (Fin D)} (e : α₁ ≃ α₂) :
    IsMPUCanonicalForm (Kraus.reindexPhysical e A) ↔ IsMPUCanonicalForm A := by
  refine ⟨fun ⟨data⟩ ↦ ?_, fun ⟨data⟩ ↦ ⟨data.reindexPhysical e⟩⟩
  rw [← reindexPhysical_reindexPhysical_symm e A]
  exact ⟨data.reindexPhysical e.symm⟩

end MPTensor

namespace MPSTensor

variable {d D : ℕ}

section MPUCanonicalFormData

variable {A : MPSTensor d D}

/-- A nonzero scalar multiplies all canonical weights and leaves the blocks
and their spectral normalization unchanged.

Source: arXiv:1703.09188, canonical-form definition, lines 259--265. -/
noncomputable def _root_.MPTensor.MPUCanonicalFormData.smul {α : Type*} [Fintype α]
    {A : MPTensor α (Fin D)} (data : MPUCanonicalFormData A) (c : ℂ) (hc : c ≠ 0) :
    MPUCanonicalFormData (fun i => c • A i) where
  r := data.r
  dim := data.dim
  dim_pos := data.dim_pos
  weights := fun k => c * data.weights k
  weights_ne_zero := fun k => mul_ne_zero hc (data.weights_ne_zero k)
  blocks := data.blocks
  blocks_canonical := data.blocks_canonical
  total_dim_eq := data.total_dim_eq
  ambient_coisometry := data.ambient_coisometry
  coisometric := data.coisometric
  reconstruct := by
    intro i
    rw [data.reconstruct i,
      RetainedBlockReconstructionData.toTensorFromBlocks_mul_weights]
    simp [Matrix.smul_mul, Matrix.mul_smul]

/-- Each weighted canonical block of a tensor with the MPU shifted trace
identities is normal.

Source: arXiv:1703.09188, Proposition `prop:normal-tensor`, lines 344--354. -/
private theorem _root_.MPTensor.MPUCanonicalFormData.weightedBlock_normal
    (data : MPUCanonicalFormData A)
    (htrace : ∀ N : ℕ, 1 < N →
      Matrix.trace (transferMatrix (Kraus.transferMap A) ^ N) = 1)
    (k : Fin data.r) :
    IsNormalTensor (fun i => data.weights k • data.blocks k i) := by
  let B : MPSTensor d (data.dim k) := fun i => data.weights k • data.blocks k i
  let _ : NeZero (data.dim k) := NeZero.of_pos (data.dim_pos k)
  have hBlockNonzero : ∃ i, data.blocks k i ≠ 0 := by
    by_contra h
    push Not at h
    have hzero : data.blocks k = 0 := by
      funext i
      exact h i
    have hrad := (data.blocks_canonical k).spectral_radius_one
    rw [hzero] at hrad
    have hmap : Kraus.transferMap (0 : MPSTensor d (data.dim k)) = 0 := by
      ext X a b
      simp
    rw [hmap, map_zero, spectrum.spectralRadius_zero] at hrad
    exact zero_ne_one hrad
  have hBnonzero : ∃ i, B i ≠ 0 := by
    obtain ⟨i, hi⟩ := hBlockNonzero
    exact ⟨i, smul_ne_zero (data.weights_ne_zero k) hi⟩
  have hIrr : Kraus.IsIrreducibleFamily B := by
    exact isIrreducibleFamily_smul (data.weights_ne_zero k)
      (data.blocks k) (data.blocks_canonical k).irreducible
  obtain ⟨ρ, radius, hρ, hRadius, hEigenvector⟩ :=
    exists_posDef_transferMap_eigenvector_of_irreducible B hIrr hBnonzero
  have hEigenvalue_eq_one : ∀ {μ : ℂ},
      Module.End.HasEigenvalue (Kraus.transferMap B) μ → μ ≠ 0 → μ = 1 := by
    intro μ hμ hμ0
    have hAmbient : Module.End.HasEigenvalue (Kraus.transferMap A) μ :=
      hasEigenvalue_transferMap_of_intertwine A B
        (data.toRetainedBlockReconstructionData.ambientBlockInclusion k)
        (data.toRetainedBlockReconstructionData.ambientBlockInclusion_conjTranspose_mul_self k)
        (data.toRetainedBlockReconstructionData.mul_ambientBlockInclusion k) hμ
    have hMatrix : Module.End.HasEigenvalue
        (transferMatrix (Kraus.transferMap A)).toLin' μ :=
      (transferMatrix_hasEigenvalue_iff (Kraus.transferMap A) μ).mp hAmbient
    have hSpectrum : μ ∈ spectrum ℂ (transferMatrix (Kraus.transferMap A)) := by
      simpa using Module.End.hasEigenvalue_iff_mem_spectrum.mp hMatrix
    exact Matrix.eq_one_of_mem_spectrum_of_forall_trace_pow_eq_one_of_one_lt
      (transferMatrix (Kraus.transferMap A)) htrace hSpectrum hμ0
  have hρne : ρ ≠ 0 := (Matrix.PosDef.isUnit hρ).ne_zero
  have hRadiusEigenvalue : Module.End.HasEigenvalue (Kraus.transferMap B) (radius : ℂ) :=
    hasEigenvalue_of_eigenvector_eq _ _ ρ hEigenvector hρne
  have hRadiusComplex : (radius : ℂ) = 1 :=
    hEigenvalue_eq_one hRadiusEigenvalue (by exact_mod_cast hRadius.ne')
  have hRadiusOne : radius = 1 := by exact_mod_cast hRadiusComplex
  have hNormal := isNormalTensor_invSqrt_smul_of_unique_peripheral
    B hIrr ρ radius hρ hRadius hEigenvector (fun μ hμ hNorm => by
      have hμ0 : μ ≠ 0 := by
        intro hzero
        subst μ
        simp only [norm_zero] at hNorm
        linarith
      rw [hRadiusOne]
      exact hEigenvalue_eq_one hμ hμ0)
  simpa [B, hRadiusOne] using hNormal

/-- The MPU block decomposition, after absorbing each nonzero weight into its
block, is also a CPSV decomposition whenever the shifted traces are one.

Source: arXiv:1703.09188, Proposition `prop:normal-tensor`, lines 344--354. -/
private noncomputable def
    _root_.MPTensor.MPUCanonicalFormData.toCanonicalFormData_of_shifted_trace
    (data : MPUCanonicalFormData A)
    (htrace : ∀ N : ℕ, 1 < N →
      Matrix.trace (transferMatrix (Kraus.transferMap A) ^ N) = 1) :
    CanonicalFormData A where
  r := data.r
  dim := data.dim
  dim_pos := data.dim_pos
  weights := fun _ => 1
  weights_ne_zero := fun _ => one_ne_zero
  blocks := fun k i => data.weights k • data.blocks k i
  blocks_normal := data.weightedBlock_normal htrace
  total_dim_le := le_of_eq data.total_dim_eq
  ambient_coisometry := data.ambient_coisometry
  coisometric := data.coisometric
  reconstruct := by
    intro i
    rw [data.reconstruct i]
    congr 1
    funext x y
    simp [toTensorFromBlocks]

/-- An MPU canonical-form decomposition with full support has one normal
ambient block when its shifted transfer traces equal one.

Source: arXiv:1703.09188, Proposition `prop:normal-tensor`, lines 344--354. -/
theorem _root_.MPTensor.MPUCanonicalFormData.isNormalTensor_of_shifted_transfer_trace
    (data : MPUCanonicalFormData A)
    (htrace : ∀ N : ℕ, 1 < N →
      Matrix.trace (transferMatrix (Kraus.transferMap A) ^ N) = 1) :
    IsNormalTensor A := by
  let cpsv := data.toCanonicalFormData_of_shifted_trace htrace
  have hr : cpsv.r = 1 := cpsv.r_eq_one_of_shifted_transfer_trace htrace
  have hfull : cpsv.HasFullSupport := data.total_dim_eq
  have hD : 0 < D := by
    rw [← data.total_dim_eq]
    apply Finset.sum_pos'
    · exact fun _ _ => Nat.zero_le _
    · have : 0 < data.r := by change data.r = 1 at hr; omega
      exact ⟨⟨0, this⟩, Finset.mem_univ _, data.dim_pos _⟩
  let _ : NeZero D := NeZero.of_pos hD
  obtain ⟨hrad, hprim⟩ :=
    spectralRadius_eq_one_and_isPrimitive_of_transferMatrix_shifted_trace
      (Kraus.transferMap A) htrace
  exact cpsv.isNormalTensor_of_r_eq_one_of_fullSupport hr hfull hrad hprim

end MPUCanonicalFormData

end MPSTensor

namespace MPOTensor

variable {α : Type*} [Fintype α] {D : ℕ}

/-- The normalized tensor of an MPU in canonical form is normal.

The canonical-form predicate excludes zero weights and unused ambient bond
coordinates, as intended in the source argument.

Source: arXiv:1703.09188, Proposition `prop:normal-tensor`, lines 344--354. -/
theorem IsMPU.isNormalTensor_normalizedFlattening_of_normalized_mpuCanonicalForm
    [DecidableEq α] [Nonempty α] [NeZero D] {U : MPTensor (α × α) (Fin D)} (hU : IsMPU U)
    (hcf : MPTensor.IsMPUCanonicalForm (normalizedFlattening U)) :
    MPTensor.IsNormalTensor (normalizedFlattening U) := by
  let e : Fin (Fintype.card (α × α)) ≃ α × α := (Fintype.equivFin (α × α)).symm
  have hcf' := (MPTensor.isMPUCanonicalForm_reindexPhysical_iff
    (A := (normalizedFlattening U)) e).2 hcf
  have hA := ((Classical.choice hcf').isNormalTensor_of_shifted_transfer_trace fun N hN => by
    rw [Kraus.transferMap_reindexPhysical_equiv]
    exact hU.trace_transferMatrix_normalizedFlattening_pow_eq_one hN).reindexPhysical
      e.symm
  rwa [MPTensor.reindexPhysical_reindexPhysical_symm] at hA

/-- The normalized tensor of an MPU in canonical form is normal. The
canonical form is assumed for the original local tensor, as in the source;
normalization multiplies each nonzero block weight by $d^{-1/2}$.

Source: arXiv:1703.09188, Proposition `prop:normal-tensor`, lines 344--354. -/
theorem IsMPU.isNormalTensor_normalizedFlattening_of_mpuCanonicalForm
    [DecidableEq α] [Nonempty α] [NeZero D] {U : MPTensor (α × α) (Fin D)} (hU : IsMPU U)
    (hcf : MPTensor.IsMPUCanonicalForm U) :
    MPTensor.IsNormalTensor (normalizedFlattening U) := by
  have hd : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos (α := α)
  have hscale : ((Real.sqrt (Fintype.card α) : ℂ)⁻¹) ≠ 0 :=
    inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hd).ne')
  have hcfNormalized : MPTensor.IsMPUCanonicalForm (normalizedFlattening U) :=
    ⟨(Classical.choice hcf).smul _ hscale⟩
  exact hU.isNormalTensor_normalizedFlattening_of_normalized_mpuCanonicalForm
    hcfNormalized

end MPOTensor

end

section

open scoped Matrix

namespace MPOTensor

variable {α : Type*} [Fintype α] [DecidableEq α] {D : ℕ}

namespace IsMPUCanonicalFormII

/-- The retained-block data of canonical form II are canonical-form data for the
normalized flattening: normal blocks are irreducible with transfer spectral radius
one, and the retained blocks fill the bond space.

Source: arXiv:1703.09188, lines 259--267 and 269--281. -/
noncomputable def normalizedFlatteningCanonicalFormData {U : MPTensor (α × α) (Fin D)}
    (hU : IsMPUCanonicalFormII U) :
    MPTensor.MPUCanonicalFormData (normalizedFlattening U) where
  toRetainedBlockReconstructionData :=
    hU.cfii.toCanonicalFormData.toRetainedBlockReconstructionData
  blocks_canonical k :=
    ⟨(hU.cfii.blocks_normal k).no_invariant_proj,
      (hU.cfii.blocks_normal k).spectral_radius_one⟩
  total_dim_eq := hU.fullSupport_eq

/-- An MPU tensor in canonical form II is in canonical form: the normal blocks of
the normalized flattening `d^{-1/2} U`, with weights multiplied by `d^{1/2}`,
reconstruct `U` on the pair alphabet.

Source: arXiv:1703.09188, canonical form, lines 259--267, and canonical form II,
lines 269--281 and 344--356. -/
theorem isMPUCanonicalForm [Nonempty α] {U : MPTensor (α × α) (Fin D)}
    (hU : IsMPUCanonicalFormII U) : MPTensor.IsMPUCanonicalForm U := by
  have hc : (Real.sqrt (Fintype.card α) : ℂ) ≠ 0 := by
    have hd : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos (α := α)
    exact_mod_cast (Real.sqrt_pos.mpr hd).ne'
  have h := hU.normalizedFlatteningCanonicalFormData.smul _ hc
  have hsqrt : (fun ij ↦ (Real.sqrt (Fintype.card α) : ℂ) • normalizedFlattening U ij) = U :=
    sqrt_smul_normalizedFlattening U
  rw [hsqrt] at h
  exact ⟨h⟩

end IsMPUCanonicalFormII

end MPOTensor

end

end MPUCanonicalForm

section PositiveCanonicalGauge

/-!
## Positive gauges and canonical representatives of normal MPUs

A positive definite left fixed point determines a trace-preserving bond gauge.
Unitary diagonalization of a right fixed point then gives canonical form II
without changing the bond dimension or the periodic operators.

Source: arXiv:1703.09188, canonical form II, lines 269–281, and the
canonical-gauge step in Proposition IV.5, lines 798–804.

### Canonical form up to similarity

An MPU tensor in canonical form is similar, by one invertible bond matrix, to an MPU tensor in
canonical form II. The source passes to canonical form II "without loss of generality" by a gauge
transformation (arXiv:1703.09188, `Papers/1703.09188/paper_v2.tex`, lines 294 and 356); this file
states that gauge as a lemma (the chapter's Lemma "Canonical form up to similarity").

The normalized tensor `d^{-1/2} U` is normal (Proposition `prop:normal-tensor`). A positive
definite fixed point `σ` of the dual transfer map gives the left-canonical gauge
`σ^{1/2} A σ^{-1/2}`, and a unitary `V` diagonalizing the fixed point of the gauged transfer map
then gives canonical form II with one block filling the bond space. The similarity is
`X = V^† σ^{1/2}`.

#### Main results

* `MPOTensor.IsMPU.exists_gauge_isMPUCanonicalFormII_of_isMPUCanonicalForm` — an MPU tensor in
  canonical form is `X⁻¹ U' X` for an invertible `X` and an MPU tensor `U'` in canonical
  form II.
-/

section

open scoped Matrix BigOperators ComplexOrder MatrixOrder

namespace MPOTensor

variable {α : Type*} [Fintype α] [DecidableEq α] {D : ℕ}

omit [Fintype α] [DecidableEq α] in
/-- The positive square-root bond gauge preserves every periodic operator.
Source: CPSV17, Proposition IV.5, lines 798–804. -/
private theorem positive_gauge_mpo_eq
    (U : MPTensor (α × α) (Fin D)) (L : Matrix (Fin D) (Fin D) ℂ) (hL : L.PosDef)
    (N : ℕ) :
    MPOTensor.mpo (fun ij ↦ CFC.sqrt L * U ij * (CFC.sqrt L)⁻¹) N =
      MPOTensor.mpo U N := by
  ext σ τ
  by_cases hN : N = 0
  · subst hN; simp [mpo_apply, mpoMatrixEntry]
  · have hne : List.ofFn σ ≠ [] := by simp [hN]
    simp only [mpo_apply, mpoMatrixEntry]
    rw [evalWord_sandwich _ U _ (Matrix.nonsing_inv_mul _ hL.isUnit_det_cfc_sqrt) _ _ hne,
      Matrix.trace_mul_comm, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hL.isUnit_det_cfc_sqrt, Matrix.one_mul]

omit [DecidableEq α] in
/-- Normalized flattening commutes with conjugation of every letter by fixed
bond matrices. -/
private theorem normalizedFlattening_conj
    (U : MPTensor (α × α) (Fin D)) (X Y : Matrix (Fin D) (Fin D) ℂ) :
    MPOTensor.normalizedFlattening (fun ij ↦ X * U ij * Y : MPTensor (α × α) (Fin D)) =
      fun ij ↦ X * (normalizedFlattening U) ij * Y := by
  funext ij
  simp only [MPOTensor.normalizedFlattening, Matrix.mul_smul, Matrix.smul_mul]

omit [Fintype α] [DecidableEq α] in
/-- Unitary bond conjugation preserves every periodic operator. -/
private theorem unitary_conj_mpo_eq
    (U : MPTensor (α × α) (Fin D)) (V : Matrix.unitaryGroup (Fin D) ℂ) (N : ℕ) :
    MPOTensor.mpo
        (fun ij ↦ (V : Matrix (Fin D) (Fin D) ℂ)ᴴ * U ij *
          (V : Matrix (Fin D) (Fin D) ℂ)) N = MPOTensor.mpo U N := by
  ext σ τ
  by_cases hN : N = 0
  · subst hN; simp [mpo_apply, mpoMatrixEntry]
  · have hne : List.ofFn σ ≠ [] := by simp [hN]
    have hVV : (V : Matrix (Fin D) (Fin D) ℂ) * (V : Matrix (Fin D) (Fin D) ℂ)ᴴ = 1 := by
      simpa only [Matrix.star_eq_conjTranspose] using Unitary.mul_star_self_of_mem V.prop
    simp only [mpo_apply, mpoMatrixEntry]
    rw [evalWord_sandwich _ U _ hVV _ _ hne, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
      hVV, Matrix.one_mul]

/-- A normal left-canonical MPU with a normalized diagonal positive fixed point
has full-support canonical-form-II data in its given coordinates.
Source: CPSV17, canonical form II, lines 269–281. -/
private noncomputable def canonicalFormII_of_normal_leftCanonical
    (U : MPTensor (α × α) (Fin D)) (hU : IsMPU U)
    (hNormal : MPTensor.IsNormalTensor (normalizedFlattening U))
    (hLeft : MPTensor.IsLeftCanonical (normalizedFlattening U))
    (ρ : Matrix (Fin D) (Fin D) ℂ) (hρpd : ρ.PosDef) (hρdiag : ρ.IsDiag)
    (hρtrace : Matrix.trace ρ = 1)
    (hρfix : Kraus.transferMap (normalizedFlattening U) ρ = ρ) :
    MPOTensor.IsMPUCanonicalFormII U := by
  let : NeZero D := ⟨hNormal.bondDim_ne_zero⟩
  refine {
    isMPU := hU
    cfii := MPSTensor.CanonicalFormIIData.ofNormalLeftCanonical
      hNormal hLeft ρ hρpd hρdiag hρfix
    fullSupport_eq := ?_
    ρ := ρ
    ρ_posDef := hρpd
    ρ_isDiag := hρdiag
    ρ_trace := hρtrace
    ρ_fixed := hρfix }
  change (∑ _ : Fin 1, D) = D
  simp

/-- Spectral normality is preserved by unitary bond conjugation. -/
private theorem unitary_conj_normal {r D : ℕ} (A : MPSTensor r D)
    (hA : MPTensor.IsNormalTensor A) (V : Matrix.unitaryGroup (Fin D) ℂ) :
    MPTensor.IsNormalTensor
      (fun i ↦ (V : Matrix (Fin D) (Fin D) ℂ)ᴴ * A i *
        (V : Matrix (Fin D) (Fin D) ℂ)) := by
  apply hA.of_gaugeEquiv
  exact (show MPTensor.GaugeEquiv A
    (fun i ↦ (V : Matrix (Fin D) (Fin D) ℂ)ᴴ * A i *
      (V : Matrix (Fin D) (Fin D) ℂ)) from
    ⟨(MPSTensor.unitaryGL V)⁻¹, fun i ↦ by simp [MPSTensor.unitaryGL]⟩).symm

/-- Unitary diagonalization after the positive square-root gauge.

Source: arXiv:1703.09188, canonical form II, lines 269–281, and the
canonical-gauge step of Proposition IV.5, lines 798–804. -/
private theorem positive_gauge_exists_diagonal_fixedPoint {n : ℕ}
    (A₀ : MPSTensor n D) (hNormal : MPTensor.IsNormalTensor A₀)
    (L : Matrix (Fin D) (Fin D) ℂ) (hL : L.PosDef)
    (hfix : Kraus.mapLM (fun i ↦ (A₀ i)ᴴ) L = L) :
    let A := Kraus.tpGauge A₀ L
    ∃ (V : Matrix.unitaryGroup (Fin D) ℂ) (ρ : Matrix (Fin D) (Fin D) ℂ),
      let B : MPSTensor n D := fun i ↦
        (V : Matrix (Fin D) (Fin D) ℂ)ᴴ * A i * (V : Matrix (Fin D) (Fin D) ℂ)
      MPTensor.SameMPV₂ A B ∧ ρ.PosDef ∧ ρ.IsDiag ∧ Matrix.trace ρ = 1 ∧
        MPTensor.IsLeftCanonical B ∧ Kraus.transferMap B ρ = ρ := by
  have hNormalTP : MPTensor.IsNormalTensor (Kraus.tpGauge A₀ L) :=
    hNormal.of_gaugeEquiv (MPSTensor.gaugeEquiv_tpGauge A₀ L hL).symm
  obtain ⟨V, Λ, hSame, hΛ, hdiag, hTP, hΛfix⟩ :=
    MPSTensor.exists_CFII_data_of_TP_of_isIrreducibleFamily _
      (Kraus.tpGauge_isTP_of_map_conjTranspose_fixedPoint _ L hL hfix)
      hNormalTP.no_invariant_proj (Nat.pos_of_ne_zero hNormal.bondDim_ne_zero)
  let : NeZero D := ⟨hNormal.bondDim_ne_zero⟩
  have htrace : 0 < Matrix.trace Λ := hΛ.trace_pos
  refine ⟨V, (Matrix.trace Λ)⁻¹ • Λ, hSame,
    hΛ.smul (RCLike.inv_pos_of_pos htrace), hdiag.smul _, ?_, hTP, ?_⟩
  · simp only [Matrix.trace_smul, smul_eq_mul, inv_mul_cancel₀ (ne_of_gt htrace)]
  · simp only [map_smul, hΛfix]

omit [DecidableEq α] in
/-- The positive square-root gauge and unitary diagonalization preserve
both source ranks. Source: CPSV17, Proposition IV.5, lines 797–804. -/
private theorem source_ranks_canonical_gauge
    (W : MPTensor (α × α) (Fin D)) (L : Matrix (Fin D) (Fin D) ℂ) (hL : L.PosDef)
    (V : Matrix.unitaryGroup (Fin D) ℂ) :
    let B : MPTensor (α × α) (Fin D) := fun ij ↦
      (V : Matrix (Fin D) (Fin D) ℂ)ᴴ *
        (CFC.sqrt L * W ij * (CFC.sqrt L)⁻¹) * (V : Matrix (Fin D) (Fin D) ℂ)
    MPOTensor.rightRank B = MPOTensor.rightRank W ∧
      MPOTensor.leftRank B = MPOTensor.leftRank W := by
  have hS : IsUnit (CFC.sqrt L) := (Matrix.isUnit_iff_isUnit_det _).2 hL.isUnit_det_cfc_sqrt
  have hSi : IsUnit ((CFC.sqrt L)⁻¹) :=
    (Matrix.isUnit_iff_isUnit_det _).2 hL.isUnit_det_inv_sqrt
  have hV : IsUnit (V : Matrix (Fin D) (Fin D) ℂ) := Unitary.isUnit_coe
  have hVs : IsUnit ((V : Matrix (Fin D) (Fin D) ℂ)ᴴ) := hV.star
  exact ⟨(MPOTensor.rightRank_virtualSandwich _
    (MPOTensor.virtualSandwich (CFC.sqrt L) W (CFC.sqrt L)⁻¹) _ hVs hV).trans
      (MPOTensor.rightRank_virtualSandwich _ W _ hS hSi),
    (MPOTensor.leftRank_virtualSandwich _
      (MPOTensor.virtualSandwich (CFC.sqrt L) W (CFC.sqrt L)⁻¹) _ hVs hV).trans
      (MPOTensor.leftRank_virtualSandwich _ W _ hS hSi)⟩

/-- The positive square-root gauge followed by unitary diagonalization gives
a full-support MPU canonical-form-II representative with the same periodic
operators and both source ranks unchanged.
This construction assumes normality and a positive definite adjoint fixed point.
It is the canonical-gauge step of arXiv:1703.09188, Proposition IV.5,
lines 798–804, with canonical form II as in lines 269–281. -/
theorem exists_canonicalFormII_positiveGauge
    (U : MPTensor (α × α) (Fin D)) (hU : IsMPU U)
    (hNormal : MPTensor.IsNormalTensor (normalizedFlattening U))
    (L : Matrix (Fin D) (Fin D) ℂ) (hL : L.PosDef)
    (hfix : Kraus.mapLM (fun i ↦ ((normalizedFlattening U) i)ᴴ) L = L) :
    ∃ V : Matrix.unitaryGroup (Fin D) ℂ,
      let B : MPTensor (α × α) (Fin D) := fun ij ↦
        (V : Matrix (Fin D) (Fin D) ℂ)ᴴ *
          (CFC.sqrt L * U ij * (CFC.sqrt L)⁻¹) * (V : Matrix (Fin D) (Fin D) ℂ)
      Nonempty (MPOTensor.IsMPUCanonicalFormII B) ∧
        (∀ N, MPOTensor.mpo B N = MPOTensor.mpo U N) ∧
        MPOTensor.rightRank B = MPOTensor.rightRank U ∧
        MPOTensor.leftRank B = MPOTensor.leftRank U := by
  let e : Fin (Fintype.card (α × α)) ≃ α × α := (Fintype.equivFin (α × α)).symm
  let A₀ : MPSTensor (Fintype.card (α × α)) D :=
    Kraus.reindexPhysical e (normalizedFlattening U)
  have hNormal₀ : MPTensor.IsNormalTensor A₀ := hNormal.reindexPhysical e
  have hfix₀ : Kraus.mapLM (fun i ↦ (A₀ i)ᴴ) L = L :=
    (congrArg (· L) (Kraus.transferMap_reindexPhysical_equiv e
      (fun ij ↦ ((normalizedFlattening U) ij)ᴴ))).trans hfix
  obtain ⟨V, ρ, -, hρ, hdiag, hρtr, hLeft, hfixρ⟩ :=
    positive_gauge_exists_diagonal_fixedPoint A₀ hNormal₀ L hL hfix₀
  have hnorm : MPOTensor.normalizedFlattening
      (fun ij ↦ (V : Matrix (Fin D) (Fin D) ℂ)ᴴ *
        (CFC.sqrt L * U ij * (CFC.sqrt L)⁻¹) * (V : Matrix (Fin D) (Fin D) ℂ) :
          MPTensor (α × α) (Fin D)) =
      fun ij ↦ (V : Matrix (Fin D) (Fin D) ℂ)ᴴ *
        Kraus.tpGauge (normalizedFlattening U) L ij * (V : Matrix (Fin D) (Fin D) ℂ) :=
    (normalizedFlattening_conj _ _ _).trans
      (congrArg (fun A : MPTensor (α × α) (Fin D) ↦ fun ij ↦
        (V : Matrix (Fin D) (Fin D) ℂ)ᴴ * A ij * (V : Matrix (Fin D) (Fin D) ℂ))
        (normalizedFlattening_conj U (CFC.sqrt L) (CFC.sqrt L)⁻¹))
  have hBe : Kraus.reindexPhysical e (MPOTensor.normalizedFlattening
      (fun ij ↦ (V : Matrix (Fin D) (Fin D) ℂ)ᴴ *
        (CFC.sqrt L * U ij * (CFC.sqrt L)⁻¹) * (V : Matrix (Fin D) (Fin D) ℂ) :
          MPTensor (α × α) (Fin D))) =
      fun i ↦ (V : Matrix (Fin D) (Fin D) ℂ)ᴴ * Kraus.tpGauge A₀ L i *
        (V : Matrix (Fin D) (Fin D) ℂ) := by
    rw [hnorm]
    rfl
  have hNormalB' : MPTensor.IsNormalTensor (Kraus.reindexPhysical e (MPOTensor.normalizedFlattening
      (fun ij ↦ (V : Matrix (Fin D) (Fin D) ℂ)ᴴ *
        (CFC.sqrt L * U ij * (CFC.sqrt L)⁻¹) * (V : Matrix (Fin D) (Fin D) ℂ) :
          MPTensor (α × α) (Fin D)))) := by
    rw [hBe]
    exact unitary_conj_normal _
      (hNormal₀.of_gaugeEquiv (MPSTensor.gaugeEquiv_tpGauge A₀ L hL).symm) V
  have hNormalB := hNormalB'.reindexPhysical e.symm
  rw [MPTensor.reindexPhysical_reindexPhysical_symm] at hNormalB
  have hLeftB : MPTensor.IsLeftCanonical (MPOTensor.normalizedFlattening
      (fun ij ↦ (V : Matrix (Fin D) (Fin D) ℂ)ᴴ *
        (CFC.sqrt L * U ij * (CFC.sqrt L)⁻¹) * (V : Matrix (Fin D) (Fin D) ℂ) :
          MPTensor (α × α) (Fin D))) :=
    (Kraus.isTP_reindexPhysical_iff e _).1 (by rw [hBe]; exact hLeft)
  have hfixB : Kraus.transferMap (MPOTensor.normalizedFlattening
      (fun ij ↦ (V : Matrix (Fin D) (Fin D) ℂ)ᴴ *
        (CFC.sqrt L * U ij * (CFC.sqrt L)⁻¹) * (V : Matrix (Fin D) (Fin D) ℂ) :
          MPTensor (α × α) (Fin D))) ρ = ρ := by
    have h : Kraus.transferMap (Kraus.reindexPhysical e (MPOTensor.normalizedFlattening
      (fun ij ↦ (V : Matrix (Fin D) (Fin D) ℂ)ᴴ *
        (CFC.sqrt L * U ij * (CFC.sqrt L)⁻¹) * (V : Matrix (Fin D) (Fin D) ℂ) :
          MPTensor (α × α) (Fin D)))) ρ = ρ := by
      rw [hBe]
      exact hfixρ
    rwa [Kraus.transferMap_reindexPhysical_equiv] at h
  have hEq (N : ℕ) : MPOTensor.mpo
      (fun ij ↦ (V : Matrix (Fin D) (Fin D) ℂ)ᴴ *
        (CFC.sqrt L * U ij * (CFC.sqrt L)⁻¹) * (V : Matrix (Fin D) (Fin D) ℂ)) N =
      MPOTensor.mpo U N :=
    (unitary_conj_mpo_eq _ V N).trans (positive_gauge_mpo_eq U L hL N)
  exact ⟨V, ⟨canonicalFormII_of_normal_leftCanonical _
    (fun N hN ↦ (hEq N).symm ▸ hU N hN) hNormalB hLeftB ρ hρ hdiag hρtr hfixB⟩,
    hEq, source_ranks_canonical_gauge U L hL V⟩

end MPOTensor

end

section

open scoped Matrix ComplexOrder MatrixOrder

namespace MPOTensor

variable {α : Type*} [Fintype α] [DecidableEq α] {D : ℕ}

/-- **Canonical form up to similarity.** An MPU tensor `U` in canonical form is similar to an MPU
tensor in canonical form II: there is an invertible bond matrix `X` such that `X U X⁻¹` is in
canonical form II. The similar tensor generates the same periodic operators as `U`.

Source: arXiv:1703.09188, `Papers/1703.09188/paper_v2.tex`, lines 294 and 356 (the gauge to
canonical form II taken without loss of generality); the chapter's Lemma "Canonical form up to
similarity". The proof follows the left-canonical gauge `σ^{1/2} A σ^{-1/2}` of the normal tensor
`A = d^{-1/2} U` by a unitary diagonalization of its fixed point. -/
theorem IsMPU.exists_gauge_isMPUCanonicalFormII_of_isMPUCanonicalForm [Nonempty α] [NeZero D]
    {U : MPTensor (α × α) (Fin D)} (hU : IsMPU U) (hcf : MPTensor.IsMPUCanonicalForm U) :
    ∃ X : GL (Fin D) ℂ, Nonempty (IsMPUCanonicalFormII (virtualSandwich
      (X : Matrix (Fin D) (Fin D) ℂ) U ((X⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ))) := by
  let e : Fin (Fintype.card (α × α)) ≃ α × α := (Fintype.equivFin (α × α)).symm
  have hNormal := hU.isNormalTensor_normalizedFlattening_of_mpuCanonicalForm hcf
  obtain ⟨σ, hσ, hσfix, -⟩ := (hNormal.reindexPhysical e).exists_tpGauge
  have hσfix' : Kraus.mapLM (fun i ↦ ((normalizedFlattening U) i)ᴴ) σ = σ :=
    (congrArg (· σ) (Kraus.transferMap_reindexPhysical_equiv e
      (fun ij ↦ ((normalizedFlattening U) ij)ᴴ))).symm.trans hσfix
  obtain ⟨V, hV, -⟩ := exists_canonicalFormII_positiveGauge U hU hNormal σ hσ hσfix'
  let S : GL (Fin D) ℂ := Matrix.nonsingInvUnit (CFC.sqrt σ) hσ.isUnit_det_cfc_sqrt
  have hX : (((MPSTensor.unitaryGL V)⁻¹ * S : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ) =
      (V : Matrix (Fin D) (Fin D) ℂ)ᴴ * CFC.sqrt σ := rfl
  have hXinv : ((((MPSTensor.unitaryGL V)⁻¹ * S)⁻¹ : GL (Fin D) ℂ) :
      Matrix (Fin D) (Fin D) ℂ) = (CFC.sqrt σ)⁻¹ * (V : Matrix (Fin D) (Fin D) ℂ) := rfl
  refine ⟨(MPSTensor.unitaryGL V)⁻¹ * S, ?_⟩
  rw [hX, hXinv]
  convert hV using 3
  funext ij
  simp only [virtualSandwich, Matrix.mul_assoc]

end MPOTensor

end

end PositiveCanonicalGauge
