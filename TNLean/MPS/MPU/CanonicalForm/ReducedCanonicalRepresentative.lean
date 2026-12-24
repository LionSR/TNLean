/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.CanonicalForm.SimpleMPU.FullSupport
import TNLean.MPS.CanonicalForm.NormalBlocks.FormII
import TNLean.MPS.Transfer.ReductionExistence
import TNLean.MPS.MPU.CanonicalForm.TransferStabilizationConverse
import TNLean.MPS.Operator.PairAlphabet
import QICLean.Kraus.BlockingTransfer
import TNLean.MPS.CanonicalForm.NormalBlocks.IrreducibleDecomposition
import TNLean.MPS.CanonicalForm.NormalBlocks.ProjectorClosureSpectral
import TNLean.MPS.Transfer.Scaling
import TNLean.MPS.Transfer.Spectrum.MPVOverlapTrace
import QICLean.Spectral.Eigenvalue.ShiftedTracePowerSpectrum

/-!
# Reduced canonical representatives of matrix product unitaries

This file constructs the reduced canonical-form-II representative used before
the matrix product unitary arguments of Cirac--Perez-Garcia--Schuch--Verstraete.
The construction removes zero and upper-triangular virtual sectors, normalizes
the retained irreducible blocks through the shifted transfer traces, and then
applies the canonical-form-II gauge.

The reduction follows arXiv:1606.00608, lines 195--255 and 1058--1077. Its use
for matrix product unitaries follows arXiv:1703.09188, lines 257--294, 319--326,
and 344--356. The final gauge is the inclusion of the unique retained block, so
the representative is written in ambient coordinates whose right fixed matrix is
the positive diagonal trace-one matrix of equation `Erightleft`, lines 269--281.

**Scope boundary (representative reduction):** The result constructs a new
tensor of no larger bond dimension with the same positive-length periodic
operator family. Equality at length zero is neither asserted nor generally
true. The construction does not transport compact-SVD source spaces or source
factors from the reduced tensor back to the original auxiliary space. See
`docs/paper-gaps/mpu_canonical_form_full_support.tex`.

## Canonical representatives of one-site injective matrix product unitaries

An MPU whose one-site matrices span the full bond algebra has a canonical-form-II
representative at the same bond dimension. The reduced representative cannot have
smaller bond dimension: equality of positive-length periodic operators gives a
rectangular reduction back to the injective tensor. The two dimension inequalities
therefore agree, and the reduction matrices form an invertible bond similarity.

References: CPSV17, arXiv:1703.09188, canonical-form discussion, lines 319–356;
MGSC18, arXiv:1706.07329v2, Proposition 20, lines 3815–3938 of `cornerproblem.tex`.
-/

@[expose] public section

section

open scoped Matrix BigOperators ComplexOrder

namespace MPOTensor

variable {α : Type*} [Fintype α] [DecidableEq α] {D : ℕ}

private theorem mpvOverlap_two_eq_zero_of_bondDim_eq_zero
    {e E : ℕ} (A : MPSTensor e E) (hE : E = 0) :
    MPTensor.mpvOverlap A A 2 = 0 := by
  subst E
  simp [MPTensor.mpvOverlap, MPTensor.mpv, MPTensor.coeff, Matrix.trace]

/-- The normalized tensor relabelled to the finite alphabet `Fin (card (α × α))`, on which the
irreducible block decomposition used below is stated. -/
private noncomputable abbrev flat (U : MPTensor (α × α) (Fin D)) :
    MPSTensor (Fintype.card (α × α)) D :=
  Kraus.reindexPhysical (Fintype.equivFin (α × α)).symm (normalizedFlattening U)

private theorem trace_transferMatrix_flat_pow_eq_one [Nonempty α] [NeZero D]
    {U : MPTensor (α × α) (Fin D)} (hU : IsMPU U) {N : ℕ} (hN : 1 < N) :
    Matrix.trace (transferMatrix (Kraus.mapLM (flat U)) ^ N) = 1 := by
  rw [Kraus.transferMap_reindexPhysical_equiv]
  exact hU.trace_transferMatrix_normalizedFlattening_pow_eq_one hN

/-- The unit shifted transfer traces of a matrix product unitary pass to every
tensor generating the same positive-length matrix product vectors as its
normalized flattening.

Source: arXiv:1703.09188, lines 344--356. -/
private theorem trace_transferMatrix_pow_eq_one_of_sameMPV₂Pos
    [Nonempty α] [NeZero D] {U : MPTensor (α × α) (Fin D)} (hU : IsMPU U)
    {E : ℕ} [NeZero E] {A : MPSTensor (Fintype.card (α × α)) E}
    (hSame : MPTensor.SameMPV₂Pos (flat U) A)
    (N : ℕ) (hN : 1 < N) :
    Matrix.trace (transferMatrix (Kraus.mapLM A) ^ N) = 1 := by
  calc
    Matrix.trace (transferMatrix (Kraus.mapLM A) ^ N) =
        MPTensor.mpvOverlap A A N :=
      MPSTensor.trace_transferMatrix_transferMap_pow_eq_mpvOverlap A N
    _ = MPTensor.mpvOverlap (flat U) (flat U) N :=
      (MPTensor.mpvOverlap_eq_of_pos_mpv_eq
        (fun {N} hN => hSame N hN) (fun {N} hN => hSame N hN)
        (Nat.zero_lt_of_lt hN)).symm
    _ = Matrix.trace
        (transferMatrix (Kraus.mapLM (flat U)) ^ N) :=
      (MPSTensor.trace_transferMatrix_transferMap_pow_eq_mpvOverlap (flat U) N).symm
    _ = 1 := trace_transferMatrix_flat_pow_eq_one hU hN

/-- Assemble a canonical-form-II presentation of a matrix product unitary from
canonical data for a tensor equal to its normalized flattening.

Source: arXiv:1703.09188, lines 269--281 and 344--356. -/
private def mpuCanonicalFormIIOfNormalizedFlatteningEq
    {E : ℕ} {V : MPTensor (α × α) (Fin E)} {A : MPTensor (α × α) (Fin E)}
    (hA : (normalizedFlattening V) = A) (hV : IsMPU V)
    (cfii : MPSTensor.CanonicalFormIIData A)
    (hfull : ∑ k, cfii.toCanonicalFormData.dim k = E)
    (ρ : Matrix (Fin E) (Fin E) ℂ) (hρpd : ρ.PosDef) (hρdiag : ρ.IsDiag)
    (hρtrace : Matrix.trace ρ = 1) (hρfix : Kraus.mapLM A ρ = ρ) :
    IsMPUCanonicalFormII V := by
  subst hA
  exact
    { isMPU := hV
      cfii := cfii
      fullSupport_eq := hfull
      ρ := ρ
      ρ_posDef := hρpd
      ρ_isDiag := hρdiag
      ρ_trace := hρtrace
      ρ_fixed := hρfix }

/-- Each nonzero irreducible block of a unit-weight direct sum whose ambient
transfer matrix has unit shifted traces `Tr(E^N) = 1` (`1 < N`) is normal. -/
private theorem isNormalTensor_block_of_shifted_transfer_trace
    {d r : ℕ} {dim : Fin r → ℕ}
    {blocks : (k : Fin r) → MPSTensor d (dim k)}
    [NeZero (∑ k : Fin r, dim k)]
    (hIrr : ∀ k, Kraus.IsIrreducibleFamily (blocks k))
    (hNonzero : ∀ k, ∃ i, blocks k i ≠ 0)
    (hDim : ∀ k, 0 < dim k)
    (hTrace : ∀ N : ℕ, 1 < N →
      Matrix.trace
        (transferMatrix (Kraus.mapLM
          (MPTensor.toTensorFromBlocks (fun _ : Fin r => (1 : ℂ)) blocks)) ^ N) = 1)
    (k : Fin r) :
    MPTensor.IsNormalTensor (blocks k) := by
  let Ared : MPSTensor d (∑ j : Fin r, dim j) :=
    MPTensor.toTensorFromBlocks (fun _ : Fin r => (1 : ℂ)) blocks
  let _ : NeZero (dim k) := NeZero.of_pos (hDim k)
  obtain ⟨ρ, radius, hρ, hRadius, hEigenvector⟩ :=
    MPSTensor.exists_posDef_transferMap_eigenvector_of_irreducible
      (blocks k) (hIrr k) (hNonzero k)
  have hEigenvalue_eq_one : ∀ {μ : ℂ},
      Module.End.HasEigenvalue (Kraus.mapLM (blocks k)) μ → μ ≠ 0 → μ = 1 := by
    intro μ hμ hμ0
    have hAmbient : Module.End.HasEigenvalue (Kraus.mapLM Ared) μ :=
      MPSTensor.hasEigenvalue_transferMap_of_intertwine Ared (blocks k)
        (MPSTensor.blockInclusion dim k)
        (MPSTensor.blockInclusion_conjTranspose_mul_self dim k)
        (fun i => by
          simpa [Ared] using
            MPSTensor.toTensorFromBlocks_mul_blockInclusion
              (fun _ : Fin r => (1 : ℂ)) blocks k i)
        hμ
    have hMatrix : Module.End.HasEigenvalue
        (transferMatrix (Kraus.mapLM Ared)).toLin' μ :=
      (transferMatrix_hasEigenvalue_iff (Kraus.mapLM Ared) μ).mp hAmbient
    have hSpectrum : μ ∈ spectrum ℂ (transferMatrix (Kraus.mapLM Ared)) := by
      simpa using Module.End.hasEigenvalue_iff_mem_spectrum.mp hMatrix
    exact Matrix.eq_one_of_mem_spectrum_of_forall_trace_pow_eq_one_of_one_lt
      (transferMatrix (Kraus.mapLM Ared)) hTrace hSpectrum hμ0
  have hρne : ρ ≠ 0 := (Matrix.PosDef.isUnit hρ).ne_zero
  have hRadiusEigenvalue : Module.End.HasEigenvalue
      (Kraus.mapLM (blocks k)) (radius : ℂ) :=
    hasEigenvalue_of_eigenvector_eq _ _ ρ hEigenvector hρne
  have hRadiusComplex : (radius : ℂ) = 1 :=
    hEigenvalue_eq_one hRadiusEigenvalue (by exact_mod_cast hRadius.ne')
  have hRadiusOne : radius = 1 := by exact_mod_cast hRadiusComplex
  have hNormal := MPSTensor.isNormalTensor_invSqrt_smul_of_unique_peripheral
    (blocks k) (hIrr k) ρ radius hρ hRadius hEigenvector (fun μ hμ hNorm => by
      have hμ0 : μ ≠ 0 := by
        intro hzero
        subst μ
        simp only [norm_zero] at hNorm
        linarith
      rw [hRadiusOne]
      exact hEigenvalue_eq_one hμ hμ0)
  simpa [hRadiusOne] using hNormal

/-- The reduced canonical-form-II representative of the relabelled normalized tensor. -/
private theorem IsMPU.exists_reduced_flat_cfii
    [Nonempty α] [NeZero D] {U : MPTensor (α × α) (Fin D)} (hU : IsMPU U) :
    ∃ (Dred : ℕ) (_hDred : 0 < Dred) (Ared : MPSTensor (Fintype.card (α × α)) Dred)
      (cfii : MPSTensor.CanonicalFormIIData Ared)
      (ρ : Matrix (Fin Dred) (Fin Dred) ℂ),
      Dred ≤ D ∧
      MPTensor.SameMPV₂Pos (flat U) Ared ∧
      MPTensor.IsNormalTensor Ared ∧
      (∑ k, cfii.toCanonicalFormData.dim k = Dred) ∧
      ρ.PosDef ∧ ρ.IsDiag ∧ Matrix.trace ρ = 1 ∧
      Kraus.mapLM Ared ρ = ρ := by
  classical
  obtain ⟨r, dim, blocks, hIrr, hNonzero, hDim, hSame, hDimLe⟩ :=
    MPSTensor.exists_irreducible_blockDecomp_nonzeroBlocks (flat U)
  let Dred : ℕ := ∑ k : Fin r, dim k
  let Ared : MPSTensor (Fintype.card (α × α)) Dred :=
    MPTensor.toTensorFromBlocks (fun _ : Fin r => (1 : ℂ)) blocks
  have hOriginalOverlap :
      MPTensor.mpvOverlap (flat U) (flat U) 2 = 1 := by
    rw [← MPSTensor.trace_transferMatrix_transferMap_pow_eq_mpvOverlap]
    exact trace_transferMatrix_flat_pow_eq_one hU (by omega)
  have hReducedOverlap : MPTensor.mpvOverlap Ared Ared 2 = 1 := by
    calc
      MPTensor.mpvOverlap Ared Ared 2 =
          MPTensor.mpvOverlap (flat U) (flat U) 2 :=
        (MPTensor.mpvOverlap_eq_of_pos_mpv_eq
          (fun {N} hN => hSame N hN) (fun {N} hN => hSame N hN) (by omega)).symm
      _ = 1 := hOriginalOverlap
  have hDred : 0 < Dred := by
    by_contra h
    have hDredZero : Dred = 0 := Nat.eq_zero_of_not_pos h
    have hzero := mpvOverlap_two_eq_zero_of_bondDim_eq_zero Ared hDredZero
    rw [hReducedOverlap] at hzero
    exact one_ne_zero hzero
  let _ : NeZero Dred := NeZero.of_pos hDred
  have hTrace : ∀ N : ℕ, 1 < N →
      Matrix.trace (transferMatrix (Kraus.mapLM Ared) ^ N) = 1 :=
    trace_transferMatrix_pow_eq_one_of_sameMPV₂Pos hU hSame
  have hBlocksNormal : ∀ k : Fin r, MPTensor.IsNormalTensor (blocks k) :=
    isNormalTensor_block_of_shifted_transfer_trace hIrr hNonzero hDim hTrace
  let data : MPTensor.CanonicalFormData Ared :=
    MPTensor.CanonicalFormData.ofBlocks hDim
      (fun _ : Fin r => (1 : ℂ)) (fun _ => one_ne_zero) blocks hBlocksNormal
  have hFull : ∑ k, data.dim k = Dred := by
    rfl
  obtain ⟨B, dataB, hGauge, hTotalDim⟩ :=
    data.exists_gaugeEquiv_canonicalFormIIData
  have hGaugePos : MPTensor.SameMPV₂Pos Ared B :=
    MPTensor.SameMPV.toSameMPV₂Pos (fun N σ => hGauge.sameMPV N σ)
  have hSameB : MPTensor.SameMPV₂Pos (flat U) B :=
    hSame.trans hGaugePos
  have hTraceB : ∀ N : ℕ, 1 < N →
      Matrix.trace (transferMatrix (Kraus.mapLM B) ^ N) = 1 :=
    trace_transferMatrix_pow_eq_one_of_sameMPV₂Pos hU hSameB
  have hFullB : ∑ k, dataB.toCanonicalFormData.dim k = Dred := by
    exact hTotalDim.trans hFull
  have hBlockCountB : dataB.r = 1 :=
    dataB.toCanonicalFormData.r_eq_one_of_shifted_transfer_trace hTraceB
  -- Change gauge to the coordinates of the unique retained block. In those
  -- ambient coordinates the diagonal positive trace-one block fixed matrix is
  -- the ambient right fixed matrix of arXiv:1703.09188, equation `Erightleft`,
  -- lines 269--294.
  let baseB := dataB.toCanonicalFormData
  let k : Fin dataB.r := ⟨0, by omega⟩
  have hdimk : dataB.dim k = Dred :=
    baseB.dim_eq_of_r_eq_one_of_fullSupport hBlockCountB hFullB k
  obtain ⟨Λ₀, hΛ₀pd, hΛ₀diag, hΛ₀fix⟩ := dataB.blocks_fixed_point k
  let _ : Nonempty (Fin (dataB.dim k)) := Fin.pos_iff_nonempty.mp (dataB.dim_pos k)
  let Λ : Matrix (Fin (dataB.dim k)) (Fin (dataB.dim k)) ℂ :=
    (Matrix.trace Λ₀)⁻¹ • Λ₀
  have hΛtracePos : 0 < Matrix.trace Λ₀ := hΛ₀pd.trace_pos
  have hΛpd : Λ.PosDef := hΛ₀pd.smul (inv_pos.mpr hΛtracePos)
  have hΛdiag : Λ.IsDiag := hΛ₀diag.smul _
  have hΛtrace : Matrix.trace Λ = 1 := by
    simp [Λ, Matrix.trace_smul, ne_of_gt hΛtracePos]
  have hΛfix : Kraus.mapLM (dataB.blocks k) Λ = Λ := by
    simp only [Λ, map_smul, hΛ₀fix]
  have hweight : dataB.weights k * starRingEnd ℂ (dataB.weights k) = 1 := by
    simpa [baseB, MPTensor.CanonicalFormData.transferEigenvalue] using
      baseB.transferEigenvalue_eq_one hTraceB k
  have hweightedFix :
      Kraus.mapLM (fun i => dataB.weights k • dataB.blocks k i) Λ = Λ := by
    rw [MPSTensor.transferMap_smul, hΛfix, hweight, one_smul]
  let V := baseB.ambientBlockInclusion k
  have hVstarV : Vᴴ * V = 1 :=
    baseB.ambientBlockInclusion_conjTranspose_mul_self k
  have hVVstar : V * Vᴴ = 1 :=
    baseB.ambientBlockInclusion_mul_conjTranspose_eq_one hBlockCountB hFullB k
  have hVfix : Kraus.mapLM B (V * Λ * Vᴴ) = V * Λ * Vᴴ := by
    rw [MPSTensor.transferMap_conj_of_intertwine B
      (fun i => dataB.weights k • dataB.blocks k i) V
      (baseB.mul_ambientBlockInclusion k) Λ, hweightedFix]
  let e : Fin Dred ≃ Fin (dataB.dim k) := finCongr hdimk.symm
  let W : Matrix (Fin Dred) (Fin Dred) ℂ := V.submatrix (Equiv.refl (Fin Dred)) e
  have hWdef : W = V.submatrix (Equiv.refl (Fin Dred)) e := rfl
  have hWconj : Wᴴ = Vᴴ.submatrix e (Equiv.refl (Fin Dred)) := by
    rw [hWdef, Matrix.conjTranspose_submatrix]
  have hWWstar : W * Wᴴ = 1 := by
    rw [hWconj, hWdef, Matrix.submatrix_mul_equiv V Vᴴ (Equiv.refl (Fin Dred)) e
      (Equiv.refl (Fin Dred)), hVVstar]
    simp
  have hWstarW : Wᴴ * W = 1 := by
    rw [hWconj, hWdef,
      Matrix.submatrix_mul_equiv Vᴴ V e (Equiv.refl (Fin Dred)) e,
      hVstarV, Matrix.submatrix_one_equiv]
  let C : MPSTensor (Fintype.card (α × α)) Dred := fun i => Wᴴ * B i * W
  have hCdef : ∀ i, C i = Wᴴ * B i * W := fun _ => rfl
  let ρ : Matrix (Fin Dred) (Fin Dred) ℂ := Λ.submatrix e e
  have hρdef : ρ = Λ.submatrix e e := rfl
  have hρpd : ρ.PosDef := hΛpd.submatrix e.injective
  have hρdiag : ρ.IsDiag := hΛdiag.submatrix e.injective
  have hρtrace : Matrix.trace ρ = 1 := by
    have hsum : Matrix.trace ρ = Matrix.trace Λ := by
      rw [hρdef]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply]
      exact Equiv.sum_comp e fun j => Λ j j
    rw [hsum, hΛtrace]
  have hρconj : W * ρ * Wᴴ = V * Λ * Vᴴ := by
    rw [hWconj, hWdef, hρdef,
      Matrix.submatrix_mul_equiv V Λ (Equiv.refl (Fin Dred)) e e,
      Matrix.submatrix_mul_equiv (V * Λ) Vᴴ (Equiv.refl (Fin Dred)) e
        (Equiv.refl (Fin Dred))]
    simp
  have hcompress : ∀ X : Matrix (Fin Dred) (Fin Dred) ℂ,
      Wᴴ * (W * X * Wᴴ) * W = X := by
    intro X
    calc
      Wᴴ * (W * X * Wᴴ) * W = (Wᴴ * W) * X * (Wᴴ * W) := by
        simp only [Matrix.mul_assoc]
      _ = X := by rw [hWstarW, Matrix.one_mul, Matrix.mul_one]
  have hintertwine : ∀ i, B i * W = W * C i := by
    intro i
    calc
      B i * W = (W * Wᴴ) * B i * W := by rw [hWWstar, Matrix.one_mul]
      _ = W * C i := by rw [hCdef]; simp only [Matrix.mul_assoc]
  have hCfix : Kraus.mapLM C ρ = ρ := by
    have hconj := MPSTensor.transferMap_conj_of_intertwine B C W hintertwine ρ
    calc
      Kraus.mapLM C ρ
          = Wᴴ * (W * Kraus.mapLM C ρ * Wᴴ) * W := (hcompress _).symm
      _ = Wᴴ * (W * ρ * Wᴴ) * W := by rw [← hconj, hρconj, hVfix, ← hρconj]
      _ = ρ := hcompress ρ
  have hrecC : ∀ i, C i = (dataB.ambient_coisometry * W)ᴴ *
      MPTensor.toTensorFromBlocks dataB.weights dataB.blocks i *
        (dataB.ambient_coisometry * W) := by
    intro i
    rw [Matrix.conjTranspose_mul, hCdef i, dataB.reconstruct i]
    simp only [Matrix.mul_assoc]
  let dataC : MPSTensor.CanonicalFormIIData C :=
    { dataB with
      ambient_coisometry := dataB.ambient_coisometry * W
      coisometric := by
        rw [Matrix.conjTranspose_mul, Matrix.mul_assoc,
          ← Matrix.mul_assoc W Wᴴ, hWWstar, Matrix.one_mul, dataB.coisometric]
      reconstruct := hrecC }
  have hFullC : ∑ k, dataC.toCanonicalFormData.dim k = Dred := hFullB
  have hSameBC : MPTensor.SameMPV₂Pos B C :=
    MPSTensor.sameMPV₂Pos_of_coisometry_reconstruction B C Wᴴ
      (by rw [Matrix.conjTranspose_conjTranspose, hWstarW])
      (fun i => by
        rw [Matrix.conjTranspose_conjTranspose]
        calc
          B i = (W * Wᴴ) * B i * (W * Wᴴ) := by
            rw [hWWstar, Matrix.one_mul, Matrix.mul_one]
          _ = W * C i * Wᴴ := by rw [hCdef]; simp only [Matrix.mul_assoc])
  have hSameC : MPTensor.SameMPV₂Pos (flat U) C :=
    hSameB.trans hSameBC
  have hTraceC : ∀ N : ℕ, 1 < N →
      Matrix.trace (transferMatrix (Kraus.mapLM C) ^ N) = 1 :=
    trace_transferMatrix_pow_eq_one_of_sameMPV₂Pos hU hSameC
  obtain ⟨hRadiusC, hPrimitiveC⟩ :=
    spectralRadius_eq_one_and_isPrimitive_of_transferMatrix_shifted_trace
      (Kraus.mapLM C) hTraceC
  have hCNormal : MPTensor.IsNormalTensor C :=
    dataC.toCanonicalFormData.isNormalTensor_of_r_eq_one_of_fullSupport
      hBlockCountB hFullC hRadiusC hPrimitiveC
  exact ⟨Dred, hDred, C, dataC, ρ, by simpa [Dred] using hDimLe,
    hSameC, hCNormal, hFullC, hρpd, hρdiag, hρtrace, hCfix⟩

/-- Every matrix product unitary has a positive-dimensional, normal,
full-support canonical-form-II representative of its normalized flattening,
written in ambient bond coordinates whose right fixed matrix is positive,
diagonal, and of trace one. The representative has no larger bond dimension
and generates the same matrix product vectors at every positive length.

The canonical-form convention in arXiv:1703.09188, lines 257--294 and 319--326,
replaces a tensor by one generating the same matrix product vectors. For a
matrix product unitary, lines 344--356 then use the shifted transfer traces to
obtain a normal representative in canonical form II. Lines 269--294 record the
further gauge transformation placing the right fixed matrix `ρ` of equation
`Erightleft` in the diagonal positive trace-one form; here that gauge is the
inclusion of the unique retained block, which carries its own diagonal fixed
matrix into the ambient coordinates. The dimension-bounded irreducible
reduction and canonical-form-II gauge are those of arXiv:1606.00608, lines
195--255 and 1058--1077. This theorem combines those steps; it is not a
separately stated theorem of either paper. -/
theorem IsMPU.exists_reduced_normalizedFlattening_cfii
    [Nonempty α] [NeZero D] {U : MPTensor (α × α) (Fin D)} (hU : IsMPU U) :
    ∃ (Dred : ℕ) (_hDred : 0 < Dred) (Ared : MPTensor (α × α) (Fin Dred))
      (cfii : MPSTensor.CanonicalFormIIData Ared)
      (ρ : Matrix (Fin Dred) (Fin Dred) ℂ),
      Dred ≤ D ∧
      MPTensor.SameMPV₂Pos (normalizedFlattening U) Ared ∧
      MPTensor.IsNormalTensor Ared ∧
      (∑ k, cfii.toCanonicalFormData.dim k = Dred) ∧
      ρ.PosDef ∧ ρ.IsDiag ∧ Matrix.trace ρ = 1 ∧
      Kraus.mapLM Ared ρ = ρ := by
  obtain ⟨Dred, hDred, A₀, cfii, ρ, hle, hSame, hNormal, hfull, hpd, hdiag, htr, hfix⟩ :=
    hU.exists_reduced_flat_cfii
  refine ⟨Dred, hDred, Kraus.reindexPhysical (Fintype.equivFin (α × α)) A₀,
    cfii.reindexPhysical (Fintype.equivFin (α × α)), ρ, hle, ?_, hNormal.reindexPhysical _, hfull,
    hpd, hdiag, htr, ?_⟩
  · intro N hN σ
    rw [MPTensor.mpv_reindexPhysical, ← hSame N hN, MPTensor.mpv_reindexPhysical]
    simp
  · rw [Kraus.transferMap_reindexPhysical_equiv]
    exact hfix

private noncomputable def ofNormalizedFlattening
    (A : MPTensor (α × α) (Fin D)) : MPTensor (α × α) (Fin D) :=
  fun ij => (Real.sqrt (Fintype.card α) : ℂ) • A ij

omit [DecidableEq α] in
private theorem normalizedFlattening_ofNormalizedFlattening [Nonempty α]
    (A : MPTensor (α × α) (Fin D)) :
    (normalizedFlattening (ofNormalizedFlattening A)) = A := by
  have hd : (0 : ℝ) < Fintype.card α := by
    exact_mod_cast Fintype.card_pos (α := α)
  have hsqrt : (Real.sqrt (Fintype.card α) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hd).ne'
  funext ij
  simp only [normalizedFlattening, ofNormalizedFlattening]
  rw [smul_smul, inv_mul_cancel₀ hsqrt, one_smul]

/-- Every matrix product unitary has a positive-dimensional
canonical-form-II matrix product unitary representative of no larger bond
dimension which generates the same periodic operators at every positive
length.

This is the representative-level form of the replacement used in
arXiv:1703.09188, lines 257--294 and 319--326, with normality supplied by the
shifted-transfer argument at lines 344--356. The canonical-form-II presentation
carries the positive diagonal trace-one ambient right fixed matrix of equation
`Erightleft`, lines 269--281. The dimension reduction and CFII gauge follow
arXiv:1606.00608, lines 195--255 and 1058--1077. This theorem does not identify
a virtual gauge between the original and reduced bond spaces, whose dimensions
may differ. -/
theorem IsMPU.exists_reduced_cfii_representative
    [Nonempty α] [NeZero D] {U : MPTensor (α × α) (Fin D)} (hU : IsMPU U) :
    ∃ (Dred : ℕ) (_hDred : 0 < Dred) (Ured : MPTensor (α × α) (Fin Dred))
      (_hcfii : IsMPUCanonicalFormII Ured),
      Dred ≤ D ∧
      (∀ N : ℕ, 0 < N → mpo Ured N = mpo U N) := by
  obtain ⟨Dred, hDred, Ared, cfii, ρ, hDimLe, hSame, _hNormal, hFull,
    hρpd, hρdiag, hρtrace, hρfix⟩ :=
    hU.exists_reduced_normalizedFlattening_cfii
  let Ured : MPTensor (α × α) (Fin Dred) := ofNormalizedFlattening Ared
  have hFlat : (normalizedFlattening Ured) = Ared :=
    normalizedFlattening_ofNormalizedFlattening Ared
  have hRaw : MPTensor.SameMPV₂Pos U Ured := by
    intro N hN σ
    have hU' : MPTensor.mpv U σ =
        MPTensor.mpv (fun ij ↦ (Real.sqrt (Fintype.card α) : ℂ) • normalizedFlattening U ij) σ := by
      have hsqrt : (fun ij ↦ (Real.sqrt (Fintype.card α) : ℂ) • normalizedFlattening U ij) = U :=
        sqrt_smul_normalizedFlattening U
      rw [hsqrt]
    rw [hU']
    change _ = MPTensor.mpv (fun ij ↦ (Real.sqrt (Fintype.card α) : ℂ) • Ared ij) σ
    simp only [MPTensor.mpv, MPTensor.coeff, Kraus.evalWord_smul, List.length_ofFn,
      Matrix.trace_smul, smul_eq_mul]
    congr 1
    exact hSame N hN σ
  have hMpo : ∀ N : ℕ, 0 < N → mpo Ured N = mpo U N := fun N hN ↦
    (sameMPV₂Pos_iff_mpo_eq.1 hRaw N hN).symm
  have hUred : IsMPU Ured := by
    intro N hN
    rw [hMpo N (Nat.zero_lt_of_lt hN)]
    exact hU N hN
  exact ⟨Dred, hDred, Ured,
    mpuCanonicalFormIIOfNormalizedFlatteningEq hFlat hUred cfii hFull ρ
      hρpd hρdiag hρtrace hρfix,
    hDimLe, hMpo⟩

end MPOTensor

end

section

namespace MPOTensor

variable {α : Type*} [Fintype α] [DecidableEq α] {D : ℕ}

/-- A one-site injective MPU admits a canonical-form-II representative at its original
bond dimension, related by a pure invertible bond similarity and preserving every
positive-length periodic operator. No canonical-form hypothesis is imposed on the
original tensor.

Sources: CPSV17, arXiv:1703.09188, lines 319–356; MGSC18, arXiv:1706.07329v2,
Proposition 20, lines 3815–3938 of `cornerproblem.tex`. -/
theorem IsMPU.exists_cfii_representative_of_isInjective [Nonempty α]
    {U : MPTensor (α × α) (Fin D)} (hU : IsMPU U) (hInj : Kraus.IsInjective U) :
    ∃ (V : MPTensor (α × α) (Fin D)) (_hV : IsMPUCanonicalFormII V)
      (X : GL (Fin D) ℂ),
      (∀ i j, V (i, j) = (X : Matrix (Fin D) (Fin D) ℂ) * U (i, j) *
        (↑X⁻¹ : Matrix (Fin D) (Fin D) ℂ)) ∧
      (∀ N : ℕ, 0 < N → mpo V N = mpo U N) := by
  let : NeZero D := hU.neZero_bond
  obtain ⟨E, _hE, V, hV, hED, hMpo⟩ := hU.exists_reduced_cfii_representative
  have hSame : MPTensor.SameMPV₂Pos V U := sameMPV₂Pos_iff_mpo_eq.2 hMpo
  obtain ⟨P, Q, hRed⟩ :=
    MPSTensor.exists_isReduction_of_isInjective_of_sameMPV₂Pos U V hInj hSame
  have hE : E = D := Nat.le_antisymm hED hRed.bondDim_le
  subst E
  have hQP : Q * P = 1 := mul_eq_one_comm.mp hRed.mul_eq_one
  let X : GL (Fin D) ℂ := ⟨Q, P, hQP, hRed.mul_eq_one⟩
  refine ⟨V, hV, X, fun i j => ?_, hMpo⟩
  change V (i, j) = Q * U (i, j) * P
  have hij : P * V (i, j) * Q = U (i, j) := by
    simpa [Kraus.evalWord] using hRed.evalWord [(i, j)]
  calc
    V (i, j) = (Q * P) * V (i, j) * (Q * P) := by
      rw [hQP, Matrix.one_mul, Matrix.mul_one]
    _ = Q * (P * V (i, j) * Q) * P := by simp only [Matrix.mul_assoc]
    _ = Q * U (i, j) * P := by rw [hij]

end MPOTensor

end
