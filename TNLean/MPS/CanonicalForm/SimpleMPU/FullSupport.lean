/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.CanonicalForm.NormalBlocks.Blocking
public import TNLean.MPS.CanonicalForm.PhysicalReindex
public import TNLean.MPS.CanonicalForm.SimpleMPU.TransferMultiplicity
public import TNLean.MPS.CanonicalForm.SimpleMPU.TransferMatrix
public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import TNLean.MPS.Tensor.DirectSum.IrreducibleDecomposition
import QICLean.Kraus.BlockingTransfer
import QICLean.Kraus.Transfer

/-!
# Full-support CPSV canonical forms

This file isolates the minimal-support condition needed when a CPSV canonical-form
representative is used as an ambient tensor.

**Scope restriction (full-support irreducibility):** This module treats the
intended reduced canonical representative in the argument for arXiv:1703.09188,
Proposition `prop:normal-tensor`. The reduced representative obtained by
omitting the ambient zero complement is constructed by
`MPOTensor.IsMPU.exists_reduced_normalizedFlattening_cfii`. The original
nonminimal tensor need not be normal, so the MPU normality theorem below still
assumes full support for that named tensor and does not claim bare `IsMPU`
implies its ambient normality. See
`docs/paper-gaps/mpu_canonical_form_full_support.tex`.
-/

@[expose] public section

open MPTensor

open scoped Matrix BigOperators Matrix.Norms.Operator ComplexOrder Kraus

namespace MPSTensor

variable {α : Type*} [Fintype α] {d D : ℕ} {A : MPTensor α (Fin D)}

namespace CanonicalFormIIData

/-- Transport canonical-form-II data across an equality of ambient tensors,
leaving `r`, `dim`, `weights`, `blocks`, and `ambient_coisometry` definitionally
unchanged. -/
def ofEq {A B : MPTensor α (Fin D)} (data : CanonicalFormIIData B) (h : A = B) :
    CanonicalFormIIData A where
  r := data.r
  dim := data.dim
  dim_pos := data.dim_pos
  weights := data.weights
  weights_ne_zero := data.weights_ne_zero
  blocks := data.blocks
  blocks_normal := data.blocks_normal
  total_dim_le := data.total_dim_le
  ambient_coisometry := data.ambient_coisometry
  coisometric := data.coisometric
  reconstruct i := by
    rw [h]
    exact data.reconstruct i
  blocks_left_canonical := data.blocks_left_canonical
  blocks_fixed_point := data.blocks_fixed_point

end CanonicalFormIIData

section CanonicalFormData

open MPTensor.CanonicalFormData

/-- A canonical-form block of ambient bond dimension makes the ambient tensor
irreducible.

**Scope restriction (full ambient block):** Proposition `prop:normal-tensor` of
arXiv:1703.09188, lines 344--354, is used for the intended reduced representative
after lines 319--326. This theorem assumes the resulting ambient-dimensional
block directly. See
`docs/paper-gaps/mpu_canonical_form_full_support.tex`. -/
theorem _root_.MPTensor.CanonicalFormData.isIrreducibleFamily_of_dim_eq
    (data : CanonicalFormData A) (k : Fin data.r) (hDim : data.dim k = D) :
    Kraus.IsIrreducibleFamily A := by
  let V := data.ambientBlockInclusion k
  have hV : Vᴴ * V = 1 := data.ambientBlockInclusion_conjTranspose_mul_self k
  have hV' : V * Vᴴ = 1 :=
    (Matrix.mul_eq_one_comm_of_card_eq (Fin D) (Fin (data.dim k)) ℂ (by simp [hDim])).mpr hV
  refine isIrreducibleFamily_of_linearEquiv (data.blocks_normal k).no_invariant_proj
    (Matrix.toLin'OfInv hV' hV) (data.weights_ne_zero k) fun i v ↦ ?_
  have h : Vᴴ * A i = data.weights k • (data.blocks k i * Vᴴ) := by
    rw [← Matrix.mul_one (A i), ← hV', ← Matrix.mul_assoc (A i),
      data.mul_ambientBlockInclusion k i, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hV,
      Matrix.one_mul, Matrix.smul_mul]
  change Vᴴ *ᵥ A i *ᵥ v = data.weights k • data.blocks k i *ᵥ Vᴴ *ᵥ v
  rw [Matrix.mulVec_mulVec, h, Matrix.smul_mulVec, Matrix.mulVec_mulVec]

/-- With a single block, every index equals the given one. -/
private theorem _root_.MPTensor.CanonicalFormData.eq_of_r_eq_one
    (data : CanonicalFormData A) (hr : data.r = 1)
    (j k : Fin data.r) : j = k := by
  apply Fin.ext
  have := j.isLt
  have := k.isLt
  omega

/-- Under full support, the unique block has the ambient bond dimension. -/
theorem _root_.MPTensor.CanonicalFormData.dim_eq_of_r_eq_one_of_fullSupport
    (data : CanonicalFormData A) (hr : data.r = 1)
    (hfull : ∑ k, data.dim k = D) (k : Fin data.r) :
    data.dim k = D := by
  have hsum : (∑ j, data.dim j) = data.dim k := by
    rw [Finset.sum_eq_single k]
    · intro j _ hj
      exact absurd (data.eq_of_r_eq_one hr j k) hj
    · intro h
      exact absurd (Finset.mem_univ k) h
  exact hsum.symm.trans hfull

/-- Under full support, the unique block inclusion is onto as well as isometric. -/
theorem _root_.MPTensor.CanonicalFormData.ambientBlockInclusion_mul_conjTranspose_eq_one
    (data : CanonicalFormData A) (hr : data.r = 1)
    (hfull : ∑ k, data.dim k = D) (k : Fin data.r) :
    data.ambientBlockInclusion k * (data.ambientBlockInclusion k)ᴴ = 1 := by
  have hdim := data.dim_eq_of_r_eq_one_of_fullSupport hr hfull k
  have hcarddim : Fintype.card (Fin D) = Fintype.card (Fin (data.dim k)) := by
    simp [hdim]
  exact (Matrix.mul_eq_one_comm_of_card_eq
      (Fin D) (Fin (data.dim k)) ℂ
      (A := data.ambientBlockInclusion k)
      (B := (data.ambientBlockInclusion k)ᴴ) hcarddim).mpr
    (data.ambientBlockInclusion_conjTranspose_mul_self k)

/-- Full support and a unique block force ambient tensor irreducibility.

**Scope restriction (unique full-support block):** This is the algebraic
irreducibility conclusion for the intended reduced representative in
arXiv:1703.09188, Proposition `prop:normal-tensor`, lines 344--354. The theorem
`MPOTensor.IsMPU.exists_reduced_normalizedFlattening_cfii` constructs the
reduced representative; this lemma supplies its full-support irreducibility
step and does not assert irreducibility of the original nonminimal tensor. See
`docs/paper-gaps/mpu_canonical_form_full_support.tex`. -/
theorem _root_.MPTensor.CanonicalFormData.isIrreducibleFamily_of_r_eq_one_of_fullSupport
    (data : CanonicalFormData A) (hr : data.r = 1)
    (hfull : ∑ k, data.dim k = D) : Kraus.IsIrreducibleFamily A := by
  let k : Fin data.r := ⟨0, by omega⟩
  exact data.isIrreducibleFamily_of_dim_eq k
    (data.dim_eq_of_r_eq_one_of_fullSupport hr hfull k)

/-- Combine the full-support one-block conclusion with supplied transfer-radius and
primitivity fields.

**Scope restriction (supplied spectral data):** The radius and primitivity fields
are the spectral conclusions of arXiv:1703.09188, Proposition
`prop:normal-tensor`, lines 349--354. The full-support premise describes the
intended reduced representative after lines 319--326. That representative is
constructed by `MPOTensor.IsMPU.exists_reduced_normalizedFlattening_cfii`; this
lemma combines its full-support conclusion with supplied spectral data and does
not make the original nonminimal tensor normal. See
`docs/paper-gaps/mpu_canonical_form_full_support.tex`. -/
theorem _root_.MPTensor.CanonicalFormData.isNormalTensor_of_r_eq_one_of_fullSupport
    (data : CanonicalFormData A) (hr : data.r = 1)
    (hfull : ∑ k, data.dim k = D)
    (hrad : spectralRadius ℂ
      ((Module.End.toContinuousLinearMap (Matrix (Fin D) (Fin D) ℂ))
        (Kraus.mapLM A)) = 1)
    (hprim : IsPrimitive (Kraus.mapLM A)) : IsNormalTensor A where
  no_invariant_proj :=
    data.isIrreducibleFamily_of_r_eq_one_of_fullSupport hr hfull
  spectral_radius_one := hrad
  primitive_transfer := hprim

end CanonicalFormData

end MPSTensor

namespace MPOTensor

variable {α : Type*} [Fintype α] {D : ℕ}

/-- The canonical-form-II convention for an MPU tensor, including the chosen
ambient right fixed point.

The normalized flattening is represented in literal CPSV canonical form II
with no unused ambient bond coordinates. The matrix `ρ` records the diagonal,
positive, trace-one right eigenvector in the same ambient coordinates as the
tensor.

Source: CPSV17, `Papers/1703.09188/paper_v2.tex`, lines 269--281 (CFII),
344--356 (normality and the standing CFII convention), and 488--502 (use of
the positive diagonal ambient matrix). -/
structure IsMPUCanonicalFormII [DecidableEq α] (U : MPTensor (α × α) (Fin D)) where
  /-- The periodic MPO family is unitary (CPSV17, lines 344--356). -/
  isMPU : IsMPU U
  /-- Literal canonical-form-II data for the normalized flattening
  (CPSV17, lines 269--281 and 344--356). -/
  cfii : MPSTensor.CanonicalFormIIData (normalizedFlattening U)
  /-- The retained CFII blocks fill the ambient bond space
  (CPSV17, lines 344--356). -/
  fullSupport_eq : ∑ k, cfii.toCanonicalFormData.dim k = D
  /-- The ambient right fixed matrix `ρ` from `Erightleft`
  (CPSV17, lines 269--281). -/
  ρ : Matrix (Fin D) (Fin D) ℂ
  /-- The ambient right fixed matrix is positive definite
  (CPSV17, lines 269--281 and 488--502). -/
  ρ_posDef : ρ.PosDef
  /-- The ambient right fixed matrix is diagonal (CPSV17, lines 269--281). -/
  ρ_isDiag : ρ.IsDiag
  /-- The normalization `(Φ|ρ) = 1` is the matrix trace normalization
  (CPSV17, lines 269--281). -/
  ρ_trace : Matrix.trace ρ = 1
  /-- The ambient matrix is the right fixed point of the normalized transfer map
  (CPSV17, lines 269--281). -/
  ρ_fixed : Kraus.mapLM (normalizedFlattening U) ρ = ρ

namespace IsMPUCanonicalFormII

/-- The bond space of an MPU in canonical form II is nonempty: the normalization
`(Φ|ρ) = 1` of `Erightleft` fails on an empty bond space, where every trace
vanishes.

Source: CPSV17, `Papers/1703.09188/paper_v2.tex`, lines 269--281. -/
theorem neZero_bond [DecidableEq α] {U : MPTensor (α × α) (Fin D)}
    (hU : IsMPUCanonicalFormII U) : NeZero D :=
  ⟨by
    rintro rfl
    have h := hU.ρ_trace
    simp [Matrix.trace] at h⟩

/-- The physical alphabet of an MPU in canonical form II is nonempty: on an empty
physical index the normalized transfer map is the zero map, so its fixed matrix
vanishes and the normalization `(Φ|ρ) = 1` of `Erightleft` fails.

Source: CPSV17, `Papers/1703.09188/paper_v2.tex`, lines 269--281. -/
theorem nonempty_phys [DecidableEq α] {U : MPTensor (α × α) (Fin D)}
    (hU : IsMPUCanonicalFormII U) : Nonempty α := by
  by_contra hempty
  have : IsEmpty α := not_nonempty_iff.mp hempty
  have hfix := hU.ρ_fixed
  rw [Kraus.transferMap_apply] at hfix
  have hzero : hU.ρ = 0 := by
    rw [← hfix]
    exact Finset.sum_eq_zero fun i _ ↦ isEmptyElim i.1
  have h := hU.ρ_trace
  rw [hzero] at h
  simp at h

/-- The physical dimension of an MPU in canonical form II is nonzero.

Source: CPSV17, `Papers/1703.09188/paper_v2.tex`, lines 269--281. -/
theorem neZero_phys {d : ℕ} {U : MPOTensor d D} (hU : IsMPUCanonicalFormII U) : NeZero d :=
  ⟨(Fin.pos_iff_nonempty.mpr hU.nonempty_phys).ne'⟩

end IsMPUCanonicalFormII

/-- Physical relabelling commutes with normalized flattening. -/
theorem normalizedFlattening_reindexPhysical {α' : Type*} [Fintype α']
    (e : α' ≃ α) (U : MPTensor (α × α) (Fin D)) :
    normalizedFlattening (MPOTensor.reindexPhysical e U) =
      MPOTensor.reindexPhysical e (normalizedFlattening U) := by
  funext ⟨i, j⟩
  simp [normalizedFlattening, MPOTensor.reindexPhysical, Fintype.card_congr e]

private theorem sqrt_pow_nat (n p : ℕ) :
    Real.sqrt ((n ^ p : ℕ) : ℝ) = Real.sqrt n ^ p := by
  induction p with
  | zero => simp
  | succ p ih =>
      rw [pow_succ, Nat.cast_mul, Real.sqrt_mul (by positivity), ih]
      simp [pow_succ]

/-- Normalization commutes with operator blocking: the normalized tensor of the blocked
operator tensor is the blocked normalized tensor.

The identity holds for every blocking length; positivity is required only when it is used to
preserve the full support and normal blocks.

Source: arXiv:1703.09188, definition `blocking`, equation `MPUblock`, equation
`eq:transfer-op`, and line 356. -/
theorem normalizedFlattening_blockOp (U : MPTensor (α × α) (Fin D)) (p : ℕ) :
    normalizedFlattening (U.blockOp p) = (normalizedFlattening U).blockOp p := by
  have hsqrtC : (Real.sqrt (Fintype.card (Fin p → α)) : ℂ) =
      (Real.sqrt (Fintype.card α) : ℂ) ^ p := by
    rw [Fintype.card_fun, Fintype.card_fin, sqrt_pow_nat]
    exact Complex.ofReal_pow _ _
  funext ⟨σ, τ⟩
  change ((Real.sqrt (Fintype.card (Fin p → α)) : ℂ)⁻¹) • U.blockOp p (σ, τ) =
    (((Real.sqrt (Fintype.card α) : ℂ)⁻¹) • U).blockOp p (σ, τ)
  rw [MPTensor.blockOp_smul, Pi.smul_apply, hsqrtC, inv_pow]

/-- Construct canonical-form-II data for a positively blocked normalized MPO tensor.

The data are blocked on the pair alphabet and relabelled along the pairing of ket and bra words.

Source: arXiv:1703.09188, Section II, lines 297--305, and Section III, line 356. -/
noncomputable def blockOpCFIIData (U : MPTensor (α × α) (Fin D))
    (data : MPSTensor.CanonicalFormIIData (normalizedFlattening U))
    (p : ℕ) (hp : 0 < p) :
    MPSTensor.CanonicalFormIIData (normalizedFlattening (U.blockOp p)) :=
  ((data.block p hp).reindexPhysical
    (Equiv.arrowProdEquivProdArrow (Fin p) (fun _ ↦ α) (fun _ ↦ α)).symm).ofEq
    ((normalizedFlattening_blockOp U p).trans
      (MPTensor.blockOp_eq_reindexPhysical_block (normalizedFlattening U) p))

/-- The normalized tensor of an MPU is normal when the chosen CPSV canonical-form
representative has full support.

**Scope restriction (full support):** Bare `IsMPU` does not imply normality for a
nonminimal ambient representative: adjoining a zero virtual direct summand preserves all
periodic operators but introduces a nontrivial invariant projection. This theorem treats
the intended reduced representative in arXiv:1703.09188, Proposition
`prop:normal-tensor`, lines 319--326 and 344--354, by requiring full support.
See `docs/paper-gaps/mpu_canonical_form_full_support.tex`. -/
theorem IsMPU.isNormalTensor_normalizedFlattening_of_cpsv
    [DecidableEq α] [Nonempty α] [NeZero D] {U : MPTensor (α × α) (Fin D)}
    (hU : IsMPU U)
    (data : MPTensor.CanonicalFormData (normalizedFlattening U))
    (hfull : ∑ k, data.dim k = D) :
    MPTensor.IsNormalTensor (normalizedFlattening U) := by
  have htrace : ∀ N : ℕ, 1 < N →
      Matrix.trace
        (transferMatrix (Kraus.mapLM (normalizedFlattening U)) ^ N) = 1 :=
    fun _ hN => hU.trace_transferMatrix_normalizedFlattening_pow_eq_one hN
  have hr : data.r = 1 :=
    data.r_eq_one_of_shifted_transfer_trace htrace
  obtain ⟨hrad, hprim⟩ :=
    spectralRadius_eq_one_and_isPrimitive_of_transferMatrix_shifted_trace
      (Kraus.mapLM (normalizedFlattening U)) htrace
  exact data.isNormalTensor_of_r_eq_one_of_fullSupport
    hr hfull hrad hprim

namespace IsMPUCanonicalFormII

/-- The normalized flattening of an MPU in canonical form II is a normal tensor.

This is the normality conclusion of CPSV17, Proposition `prop:normal-tensor`,
`Papers/1703.09188/paper_v2.tex`, lines 344--356. -/
theorem isNormalTensor_normalizedFlattening
    [DecidableEq α] [Nonempty α] [NeZero D] {U : MPTensor (α × α) (Fin D)}
    (hU : IsMPUCanonicalFormII U) :
    MPTensor.IsNormalTensor (normalizedFlattening U) :=
  hU.isMPU.isNormalTensor_normalizedFlattening_of_cpsv
    hU.cfii.toCanonicalFormData hU.fullSupport_eq

/-- Bijective relabelling of the physical alphabet preserves canonical form II of an MPU
with the same ambient fixed matrix. -/
noncomputable def reindexPhysical {α' : Type*} [Fintype α'] [DecidableEq α']
    [DecidableEq α] {U : MPTensor (α × α) (Fin D)}
    (hU : IsMPUCanonicalFormII U) (e : α' ≃ α) :
    IsMPUCanonicalFormII (MPOTensor.reindexPhysical e U) where
  isMPU := hU.isMPU.reindexPhysical e
  cfii := (hU.cfii.reindexPhysical (Equiv.prodCongr e e)).ofEq
    (normalizedFlattening_reindexPhysical e U)
  fullSupport_eq := hU.fullSupport_eq
  ρ := hU.ρ
  ρ_posDef := hU.ρ_posDef
  ρ_isDiag := hU.ρ_isDiag
  ρ_trace := hU.ρ_trace
  ρ_fixed := by
    rw [normalizedFlattening_reindexPhysical]
    change Kraus.mapLM
      (Kraus.reindexPhysical (Equiv.prodCongr e e) (normalizedFlattening U))
      hU.ρ = hU.ρ
    rw [Kraus.transferMap_reindexPhysical_equiv]
    exact hU.ρ_fixed

end IsMPUCanonicalFormII

end MPOTensor
