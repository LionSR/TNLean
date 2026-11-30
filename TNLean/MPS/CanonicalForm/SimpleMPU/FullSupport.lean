/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import QICLean.Channel.Peripheral.Spectrum.Spectrum
import TNLean.MPS.CanonicalForm.NormalBlocks.Blocking
import TNLean.MPS.CanonicalForm.PhysicalReindex
import TNLean.MPS.Tensor.DirectSum.IrreducibleDecomposition
import TNLean.MPS.Operator.Product.PhysicalBlocking
import TNLean.MPS.CanonicalForm.SimpleMPU.TransferMultiplicity
import TNLean.MPS.CanonicalForm.SimpleMPU.TransferMatrix

/-!
# Full-support CPSV canonical forms

This file isolates the minimal-support condition needed when a CPSV canonical-form
representative is used as an ambient tensor.

**Scope restriction (full-support irreducibility):** This module treats the
intended reduced canonical representative in the argument for arXiv:1703.09188,
Proposition `prop:normal-tensor`. The reduced representative obtained by
omitting the ambient zero complement is constructed by
`MPOTensor.IsMPU.exists_reduced_normalizedFlattening_cfii`. The original
nonminimal tensor need not be normal, so the MPU normality capstone below still
assumes full support for that named tensor and does not claim bare `IsMPU`
implies its ambient normality. See
`docs/paper-gaps/mpu_canonical_form_full_support.tex`.
-/

open MPTensor

open scoped Matrix BigOperators Matrix.Norms.Operator ComplexOrder Kraus

namespace MPSTensor

variable {α : Type*} [Fintype α] {d D : ℕ} {A : MPTensor α (Fin D)}

section CanonicalFormData

open MPTensor.CanonicalFormData

/-- The CPSV blocks occupy the entire ambient bond space.

**Local fix (full support):** This condition excludes an ambient zero complement. It
describes the intended reduced representative used in arXiv:1703.09188, Proposition
`prop:normal-tensor`, lines 319--326 and 344--354, rather than every tensor satisfying
the paper's literal canonical-form definition. See
`docs/paper-gaps/mpu_canonical_form_full_support.tex`. -/
def _root_.MPTensor.CanonicalFormData.HasFullSupport (data : CanonicalFormData A) :
    Prop :=
  ∑ k, data.dim k = D

/-- Full support is preserved by blocking a positive number of sites.

Source: arXiv:1703.09188, Section II, lines 297--305, and Section III, line 356. -/
theorem _root_.MPTensor.CanonicalFormData.hasFullSupport_block
    (data : CanonicalFormData A)
    (hfull : data.HasFullSupport) (p : ℕ) (hp : 0 < p) :
    (data.block p hp).HasFullSupport := by
  change ∑ k, data.dim k = D
  exact hfull

/-- Full support is unchanged by a bijective relabeling of the physical alphabet. -/
theorem _root_.MPTensor.CanonicalFormData.hasFullSupport_reindexPhysical
    {α' : Type*} [Fintype α'] (data : CanonicalFormData A)
    (hfull : data.HasFullSupport) (e : α' ≃ α) :
    (data.reindexPhysical e).HasFullSupport := by
  change ∑ k, data.dim k = D
  exact hfull

end CanonicalFormData

namespace CanonicalFormIIData

/-- Full support is preserved when canonical-form-II data are cast along an equality of
ambient tensors. -/
theorem hasFullSupport_cast {A B : MPTensor α (Fin D)} (data : CanonicalFormIIData B)
    (hfull : data.toCanonicalFormData.HasFullSupport) (h : A = B) :
    (h.symm ▸ data).toCanonicalFormData.HasFullSupport := by
  subst h
  exact hfull

end CanonicalFormIIData

section CanonicalFormData

open MPTensor.CanonicalFormData

omit [Fintype α] in
/-- Tensor irreducibility is invariant under simultaneous bond-index reindexing. -/
private theorem _root_.MPTensor.CanonicalFormData.isIrreducibleFamily_reindexBond
    {n m : ℕ} (e : Fin n ≃ Fin m) (B : MPTensor α (Fin n))
    (hB : Kraus.IsIrreducibleFamily B) :
    Kraus.IsIrreducibleFamily (fun i => Matrix.reindex e e (B i)) := by
  classical
  intro hHas
  apply hB
  rcases hHas with ⟨P, hP, hP0, hP1, hInv⟩
  let Q := Matrix.reindex e.symm e.symm P
  refine ⟨Q, ?_, ?_, ?_, ?_⟩
  · constructor
    · change (Matrix.reindex e.symm e.symm P)ᴴ = Matrix.reindex e.symm e.symm P
      rw [Matrix.conjTranspose_reindex]
      exact congrArg (Matrix.reindex e.symm e.symm) hP.1
    · change Matrix.reindex e.symm e.symm P * Matrix.reindex e.symm e.symm P =
        Matrix.reindex e.symm e.symm P
      change Matrix.reindexLinearEquiv ℂ ℂ e.symm e.symm P *
        Matrix.reindexLinearEquiv ℂ ℂ e.symm e.symm P =
        Matrix.reindexLinearEquiv ℂ ℂ e.symm e.symm P
      rw [Matrix.reindexLinearEquiv_mul]
      exact congrArg (Matrix.reindex e.symm e.symm) hP.2
  · intro hQ
    apply hP0
    simpa [Q] using congrArg (Matrix.reindex e e) hQ
  · intro hQ
    apply hP1
    simpa [Q] using congrArg (Matrix.reindex e e) hQ
  · intro i
    have h := congrArg (Matrix.reindex e.symm e.symm) (hInv i)
    change Matrix.reindexLinearEquiv ℂ ℂ e.symm e.symm
      ((1 - P) * Matrix.reindexLinearEquiv ℂ ℂ e e (B i) * P) = 0 at h
    change (Matrix.reindexRingEquiv ℂ e.symm)
      ((1 - P) * (Matrix.reindexRingEquiv ℂ e) (B i) * P) = 0 at h
    rw [map_mul, map_mul] at h
    have hone : (1 - P).submatrix e e = 1 - P.submatrix e e := by
      ext x y
      simp [Matrix.one_apply]
    have hone' : (Matrix.reindexRingEquiv ℂ e.symm) (1 - P) =
        1 - (Matrix.reindexRingEquiv ℂ e.symm) P := hone
    rw [hone'] at h
    simpa [Q] using h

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
  classical
  have hsum : ∑ j : Fin data.r, data.dim j = D := by
    apply Nat.le_antisymm data.total_dim_le
    calc
      D = data.dim k := hDim.symm
      _ ≤ ∑ j : Fin data.r, data.dim j :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
  have huniq : ∀ j : Fin data.r, j = k := by
    intro j
    by_contra hj
    have hle : data.dim k + data.dim j ≤ ∑ q : Fin data.r, data.dim q := by
      exact Finset.add_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
        (Finset.mem_univ j) (Ne.symm hj)
    have hjpos := data.dim_pos j
    omega
  have hkval : k.val = 0 := by
    let z : Fin data.r := ⟨0, Nat.zero_lt_of_lt k.isLt⟩
    exact congrArg Fin.val (huniq z).symm
  let : IsEmpty (Fin k) := Fin.isEmpty_iff.mpr hkval
  let eTotal : Fin (∑ j : Fin data.r, data.dim j) ≃ Fin D := finCongr hsum
  let eBlock : Fin (data.dim k) ≃ Fin D := finCongr hDim
  let U : Matrix (Fin D) (Fin D) ℂ :=
    data.ambient_coisometry.submatrix eTotal.symm (Equiv.refl _)
  let B : MPTensor α (Fin D) := fun i => Matrix.reindex eBlock eBlock (data.blocks k i)
  have hUcois : U * Uᴴ = 1 := by
    unfold U
    rw [Matrix.conjTranspose_submatrix]
    rw [Matrix.submatrix_mul_equiv data.ambient_coisometry
      data.ambient_coisometryᴴ eTotal.symm (Equiv.refl _) eTotal.symm]
    rw [data.coisometric]
    ext x y
    simp [Matrix.one_apply]
  have hUunit : IsUnit U := by
    have hUiso : Uᴴ * U = 1 := mul_eq_one_comm.mpr hUcois
    exact ⟨⟨U, Uᴴ, hUcois, hUiso⟩, rfl⟩
  have hB : Kraus.IsIrreducibleFamily B := by
    exact isIrreducibleFamily_reindexBond eBlock (data.blocks k)
      (data.blocks_normal k).no_invariant_proj
  have hassembled : ∀ i,
      Matrix.reindex eTotal eTotal
          (toTensorFromBlocks (α := α) data.weights data.blocks i) =
        data.weights k • B i := by
    intro i
    ext x y
    change Matrix.blockDiagonal' (fun q => data.weights q • data.blocks q i)
      (finSigmaFinEquiv.symm (eTotal.symm x))
      (finSigmaFinEquiv.symm (eTotal.symm y)) = _
    generalize hsxdef : finSigmaFinEquiv.symm (eTotal.symm x) = sx
    generalize hsydef : finSigmaFinEquiv.symm (eTotal.symm y) = sy
    rcases sx with ⟨sxj, sxi⟩
    rcases sy with ⟨syj, syi⟩
    have hsxj : sxj = k := huniq sxj
    have hsyj : syj = k := huniq syj
    subst sxj
    subst syj
    change Matrix.blockDiagonal' (fun q => data.weights q • data.blocks q i)
      ⟨k, sxi⟩ ⟨k, syi⟩ = _
    rw [Matrix.blockDiagonal'_apply_eq]
    simp only [Matrix.smul_apply, B, Matrix.reindex_apply]
    congr 2
    · apply Fin.ext
      have hxpair := finSigmaFinEquiv_apply (⟨k, sxi⟩ :
        (q : Fin data.r) × Fin (data.dim q))
      have hxinv := congrArg Fin.val (finSigmaFinEquiv.apply_symm_apply (eTotal.symm x))
      have hxcoord : sxi.val = (eTotal.symm x).val := by
        have hpair : (finSigmaFinEquiv (⟨k, sxi⟩ :
            (q : Fin data.r) × Fin (data.dim q))).val = (eTotal.symm x).val := by
          rw [← hsxdef]
          exact hxinv
        simpa [hkval] using hxpair.symm.trans hpair
      have hxTotal := congrArg Fin.val (eTotal.apply_symm_apply x)
      have hxBlock := congrArg Fin.val (eBlock.apply_symm_apply x)
      exact hxcoord.trans (hxTotal.trans hxBlock.symm)
    · apply Fin.ext
      have hypair := finSigmaFinEquiv_apply (⟨k, syi⟩ :
        (q : Fin data.r) × Fin (data.dim q))
      have hyinv := congrArg Fin.val (finSigmaFinEquiv.apply_symm_apply (eTotal.symm y))
      have hycoord : syi.val = (eTotal.symm y).val := by
        have hpair : (finSigmaFinEquiv (⟨k, syi⟩ :
            (q : Fin data.r) × Fin (data.dim q))).val = (eTotal.symm y).val := by
          rw [← hsydef]
          exact hyinv
        simpa [hkval] using hypair.symm.trans hpair
      have hyTotal := congrArg Fin.val (eTotal.apply_symm_apply y)
      have hyBlock := congrArg Fin.val (eBlock.apply_symm_apply y)
      exact hycoord.trans (hyTotal.trans hyBlock.symm)
  have hrec : ∀ i, A i = Uᴴ * (data.weights k • B i) * U := by
    intro i
    rw [data.reconstruct i, ← hassembled i]
    symm
    unfold U eTotal
    rw [Matrix.conjTranspose_submatrix]
    change data.ambient_coisometryᴴ.submatrix (Equiv.refl _) (finCongr hsum).symm *
      (toTensorFromBlocks data.weights data.blocks i).submatrix
        (finCongr hsum).symm (finCongr hsum).symm *
      data.ambient_coisometry.submatrix (finCongr hsum).symm (Equiv.refl _) = _
    rw [Matrix.submatrix_mul_equiv data.ambient_coisometryᴴ
      (toTensorFromBlocks data.weights data.blocks i) (Equiv.refl _) (finCongr hsum).symm
      (finCongr hsum).symm]
    rw [Matrix.submatrix_mul_equiv
      (data.ambient_coisometryᴴ * toTensorFromBlocks data.weights data.blocks i)
      data.ambient_coisometry (Equiv.refl _) (finCongr hsum).symm (Equiv.refl _)]
    simp
  have hirr := isIrreducibleFamily_smul_conj B hB hUunit (data.weights_ne_zero k)
  have hinv : U⁻¹ = Uᴴ := Matrix.inv_eq_left_inv (mul_eq_one_comm.mpr hUcois)
  convert hirr using 1
  funext i
  rw [hrec i, hinv, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]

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
    (hfull : data.HasFullSupport) (k : Fin data.r) :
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
    (hfull : data.HasFullSupport) (k : Fin data.r) :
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
    (hfull : data.HasFullSupport) : Kraus.IsIrreducibleFamily A := by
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
    (hfull : data.HasFullSupport)
    (hrad : spectralRadius ℂ
      ((Module.End.toContinuousLinearMap (Matrix (Fin D) (Fin D) ℂ))
        (Kraus.transferMap A)) = 1)
    (hprim : IsPrimitive (Kraus.transferMap A)) : IsNormalTensor A where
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
  ρ_fixed : Kraus.transferMap (normalizedFlattening U) ρ = ρ

namespace IsMPUCanonicalFormII

/-- The CFII blocks of an MPU in canonical form II fill its ambient bond space. -/
theorem hasFullSupport [DecidableEq α] {U : MPTensor (α × α) (Fin D)}
    (hU : IsMPUCanonicalFormII U) :
    hU.cfii.toCanonicalFormData.HasFullSupport :=
  hU.fullSupport_eq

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
  ((normalizedFlattening_blockOp U p).trans
    (MPTensor.blockOp_eq_reindexPhysical_block (normalizedFlattening U) p)).symm ▸
    (data.block p hp).reindexPhysical
      (Equiv.arrowProdEquivProdArrow (Fin p) (fun _ ↦ α) (fun _ ↦ α)).symm

/-- Full support of canonical-form-II data is preserved by any positive operator blocking.

Source: arXiv:1703.09188, lines 269--281 and 297--305. -/
theorem hasFullSupport_blockOpCFIIData {U : MPTensor (α × α) (Fin D)}
    (data : MPSTensor.CanonicalFormIIData (normalizedFlattening U))
    (hfull : data.toCanonicalFormData.HasFullSupport)
    (p : ℕ) (hp : 0 < p) :
    (blockOpCFIIData U data p hp).toCanonicalFormData.HasFullSupport := by
  unfold blockOpCFIIData
  refine MPSTensor.CanonicalFormIIData.hasFullSupport_cast _ ?_
    ((normalizedFlattening_blockOp U p).trans
      (MPTensor.blockOp_eq_reindexPhysical_block (normalizedFlattening U) p))
  exact hfull

/-- Normalization commutes with physical blocking: the normalized tensor of the blocked
operator tensor is the blocked normalized tensor.

Source: arXiv:1703.09188, definition `blocking`, equation `MPUblock`, equation
`eq:transfer-op`, and line 356. -/
theorem normalizedFlattening_blockTensor {d : ℕ} (U : MPOTensor d D) (p : ℕ) :
    normalizedFlattening (MPOTensor.blockTensor U p) =
      MPOTensor.blockTensor (normalizedFlattening U) p := by
  rw [MPOTensor.blockTensor, normalizedFlattening_reindexPhysical, normalizedFlattening_blockOp]
  rfl

/-- Construct canonical-form-II data for a positively blocked normalized MPO tensor.

Source: arXiv:1703.09188, Section II, lines 297--305, and Section III, line 356. -/
noncomputable def blockTensorCFIIData {d : ℕ} (U : MPOTensor d D)
    (data : MPSTensor.CanonicalFormIIData (normalizedFlattening U))
    (p : ℕ) (hp : 0 < p) :
    MPSTensor.CanonicalFormIIData (normalizedFlattening (MPOTensor.blockTensor U p)) :=
  (normalizedFlattening_reindexPhysical (Kraus.decodeBlockEquiv d p) (U.blockOp p)).symm ▸
    (blockOpCFIIData U data p hp).reindexPhysical
      (Equiv.prodCongr (Kraus.decodeBlockEquiv d p) (Kraus.decodeBlockEquiv d p))

/-- Full support of canonical-form-II data is preserved by any positive physical blocking.

Source: arXiv:1703.09188, lines 269--281 and 297--305. -/
theorem hasFullSupport_blockTensorCFIIData {d : ℕ} {U : MPOTensor d D}
    (data : MPSTensor.CanonicalFormIIData (normalizedFlattening U))
    (hfull : data.toCanonicalFormData.HasFullSupport)
    (p : ℕ) (hp : 0 < p) :
    (blockTensorCFIIData U data p hp).toCanonicalFormData.HasFullSupport := by
  unfold blockTensorCFIIData
  refine MPSTensor.CanonicalFormIIData.hasFullSupport_cast
    ((blockOpCFIIData U data p hp).reindexPhysical
      (Equiv.prodCongr (Kraus.decodeBlockEquiv d p) (Kraus.decodeBlockEquiv d p))) ?_
    (normalizedFlattening_reindexPhysical (Kraus.decodeBlockEquiv d p) (U.blockOp p))
  exact hasFullSupport_blockOpCFIIData data hfull p hp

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
    (hfull : data.HasFullSupport) :
    MPTensor.IsNormalTensor (normalizedFlattening U) := by
  have htrace : ∀ N : ℕ, 1 < N →
      Matrix.trace
        (transferMatrix (Kraus.transferMap (normalizedFlattening U)) ^ N) = 1 :=
    fun _ hN => hU.trace_transferMatrix_normalizedFlattening_pow_eq_one hN
  have hr : data.r = 1 :=
    data.r_eq_one_of_shifted_transfer_trace htrace
  obtain ⟨hrad, hprim⟩ :=
    spectralRadius_eq_one_and_isPrimitive_of_transferMatrix_shifted_trace
      (Kraus.transferMap (normalizedFlattening U)) htrace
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
    hU.cfii.toCanonicalFormData hU.hasFullSupport

/-- Bijective relabelling of the physical alphabet preserves canonical form II of an MPU
with the same ambient fixed matrix. -/
noncomputable def reindexPhysical {α' : Type*} [Fintype α'] [DecidableEq α']
    [DecidableEq α] {U : MPTensor (α × α) (Fin D)}
    (hU : IsMPUCanonicalFormII U) (e : α' ≃ α) :
    IsMPUCanonicalFormII (MPOTensor.reindexPhysical e U) where
  isMPU := hU.isMPU.reindexPhysical e
  cfii := (normalizedFlattening_reindexPhysical e U).symm ▸
    hU.cfii.reindexPhysical (Equiv.prodCongr e e)
  fullSupport_eq := MPSTensor.CanonicalFormIIData.hasFullSupport_cast
    (hU.cfii.reindexPhysical (Equiv.prodCongr e e)) hU.hasFullSupport
    (normalizedFlattening_reindexPhysical e U)
  ρ := hU.ρ
  ρ_posDef := hU.ρ_posDef
  ρ_isDiag := hU.ρ_isDiag
  ρ_trace := hU.ρ_trace
  ρ_fixed := by
    rw [normalizedFlattening_reindexPhysical]
    change Kraus.transferMap
      (Kraus.reindexPhysical (Equiv.prodCongr e e) (normalizedFlattening U))
      hU.ρ = hU.ρ
    rw [Kraus.transferMap_reindexPhysical_equiv]
    exact hU.ρ_fixed

end IsMPUCanonicalFormII

end MPOTensor
