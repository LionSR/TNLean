/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.Symmetry.ContinuousFamily.CompactMinimalClassStability
import TNLean.MPS.Symmetry.ContinuousFamily.SupportPeriodicDecomposition
import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.MultiBlockSpectralContinuity

/-!
# Unitary gauge upgrade and limit-block matching for multi-block ground spaces

Proves unitary gauge-phase upgrading and limit-block identification for convergent sequences of
unital normal multi-block MPS ground-space tensors:

1. `exists_unitary_unitPhase_of_gaugePhaseEquiv_isNormal_unital`: upgrades `GaugePhaseEquiv`
   between unital normal tensors to a unitary bond gauge and unit-modulus phase preserving trace-1
   adjoint stationary densities.
2. `mixedMapSpectralRadius_lt_one_of_not_gaugePhase_unital`: strict mixed-transfer spectral
   contraction for non-equivalent unital normal blocks.
3. `exists_limit_block_match_of_groundSpace`: every stationary support compression `C x` of a
   convergent ground-space sequence is normal and unitarily gauge-phase equivalent to a block
   `A₀ (σ x)` of the limit ground-space basis.

Source: Schuch–Pérez-García–Cirac, `arXiv:1010.3732`, §II.F & Appendix C;
Cirac–Pérez-García–Schuch–Verstraete, `arXiv:1606.00608`, Theorem `Th:FT`.
-/

set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.mathlibStandardSet true

noncomputable section

open Filter Topology ManyBody MPOTensor MPSTensor MPTensor
open scoped BigOperators Matrix ComplexOrder MatrixOrder InnerProductSpace NNReal ENNReal
open scoped Matrix.Norms.Operator

namespace MPSTensor.MPOSymmetry

private theorem exists_faithful_adjoint_fixed_of_isNormal_unital {d D : ℕ} [NeZero D]
    {A : MPSTensor d D} (hNorm : Kraus.IsNormal A) (hU : Kraus.IsUnital A) :
    ∃ τ : Matrix (Fin D) (Fin D) ℂ,
      τ.PosDef ∧ Kraus.adjointMap A τ = τ ∧ τ.trace = 1 := by
  have hLetter : ∃ i, A i ≠ 0 := by
    by_contra! hZero
    have h1 := Kraus.map_one_of_isUnital A hU
    simp only [Kraus.map_apply, hZero, Matrix.zero_mul, Finset.sum_const_zero] at h1
    exact one_ne_zero h1.symm
  obtain ⟨Λ, r, hΛ, _, hEig⟩ := Kraus.exists_posDef_adjoint_eigenvector A
    (Kraus.isIrreducibleMap_mapLM_of_isIrreducibleFamily A
      (isIrreducibleFamily_of_isNormal A hNorm)) hLetter
  have hr : (r : ℂ) = 1 := mul_right_cancel₀ hΛ.trace_pos.ne' (by
    have htr := (Kraus.trace_mul_mapLM_adjoint A rfl Λ 1).symm
    have h1 : Kraus.mapLM A 1 = 1 := Kraus.map_one_of_isUnital A hU
    rw [h1, hEig, Matrix.mul_one, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul] at htr
    simpa only [one_mul] using htr)
  have hFix : Kraus.adjointMap A Λ = Λ := by
    simpa only [Kraus.mapLM_apply, Kraus.map_apply, Matrix.conjTranspose_conjTranspose,
      Kraus.adjointMap_apply, hr, one_smul] using hEig
  have htr : 0 < Λ.trace := hΛ.trace_pos
  refine ⟨Λ.trace⁻¹ • Λ, hΛ.smul (inv_pos.mpr htr), ?_, ?_⟩
  · simpa only [Kraus.adjointMap_apply, Matrix.mul_smul, Matrix.smul_mul, ← Finset.smul_sum] using
      congrArg (Λ.trace⁻¹ • ·) hFix
  · rw [Matrix.trace_smul, smul_eq_mul, inv_mul_cancel₀ htr.ne']

private theorem finrank_transferFixed_eq_one_of_isNormal_unital {d D : ℕ} [NeZero D]
    {A : MPSTensor d D} (hN : Kraus.IsNormal A) (hU : Kraus.IsUnital A) :
    Module.finrank ℂ (Module.End.eigenspace (Kraus.transferMap A) 1) = 1 := by
  have h1 : Kraus.mapLM A 1 = ((1 : ℝ) : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ) := by
    simpa only [Kraus.mapLM_apply, Complex.ofReal_one, one_smul] using
      Kraus.map_one_of_isUnital A hU
  simpa only [Complex.ofReal_one] using finrank_eigenspace_eq_one_of_irreducible_positive
    (Kraus.mapLM A) (Kraus.isPositiveMap_mapLM A)
    (Kraus.isIrreducibleMap_mapLM_of_isIrreducibleFamily A (isIrreducibleFamily_of_isNormal A hN))
    zero_le_one Matrix.PosDef.one h1

private theorem gaugePhaseEquiv_symm' {d D : ℕ} {A B : MPSTensor d D}
    (h : GaugePhaseEquiv A B) : GaugePhaseEquiv B A := by
  obtain ⟨X, c, hc, hAB⟩ := h
  let Xm : Matrix (Fin D) (Fin D) ℂ := X.val
  let Xi : Matrix (Fin D) (Fin D) ℂ := (X⁻¹ : GL (Fin D) ℂ).val
  have hXinv : Xi * Xm = 1 := Units.inv_mul X
  refine ⟨X⁻¹, c⁻¹, inv_ne_zero hc, fun i ↦ ?_⟩
  have h1 := congrArg (fun Z ↦ c⁻¹ • (Xi * Z * Xm)) (hAB i)
  change A i = c⁻¹ • (Xi * B i * Xm)
  have h2 : c⁻¹ • (Xi * (c • (Xm * A i * Xi)) * Xm) = A i := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, inv_mul_cancel₀ hc, one_smul,
      Matrix.mul_assoc, ← Matrix.mul_assoc Xi Xm, hXinv, Matrix.one_mul, Matrix.mul_one]
  exact h2.symm.trans h1.symm

/-- **Unitary gauge and unit-modulus phase upgrade:** if two unital normal MPS tensors `C₁, C₂` of
the same bond dimension satisfy `GaugePhaseEquiv C₁ C₂`, then they are related by a unitary matrix
`U : Matrix.unitaryGroup (Fin D) ℂ` and a unit-modulus scalar `ω : ℂ` (`‖ω‖ = 1`), and `U`
conjugates every trace-one adjoint stationary matrix of `C₂` to that of `C₁`.
Source: CPSV16, `arXiv:1606.00608`, Theorem `Th:FT` & Lemma `Lem:uni`. -/
theorem exists_unitary_unitPhase_of_gaugePhaseEquiv_isNormal_unital {d D : ℕ} [NeZero D]
    {C₁ C₂ : MPSTensor d D} (hN₁ : Kraus.IsNormal C₁) (hU₁ : Kraus.IsUnital C₁)
    (hN₂ : Kraus.IsNormal C₂) (hU₂ : Kraus.IsUnital C₂) (hGP : GaugePhaseEquiv C₁ C₂) :
    ∃ (ω : ℂ) (U : Matrix.unitaryGroup (Fin D) ℂ), ‖ω‖ = 1 ∧
      (∀ i, C₁ i = ω • (U : Matrix _ _ ℂ) * C₂ i * (U : Matrix _ _ ℂ)ᴴ) ∧
      (∀ τ₁ τ₂ : Matrix (Fin D) (Fin D) ℂ,
        Kraus.adjointMap C₁ τ₁ = τ₁ → τ₁.trace = 1 →
        Kraus.adjointMap C₂ τ₂ = τ₂ → τ₂.trace = 1 →
        (U : Matrix _ _ ℂ) * τ₂ * (U : Matrix _ _ ℂ)ᴴ = τ₁) := by
  obtain ⟨X, c, hc, hC⟩ := gaugePhaseEquiv_symm' hGP
  let Xm : Matrix (Fin D) (Fin D) ℂ := X.val
  let Xi : Matrix (Fin D) (Fin D) ℂ := (X⁻¹ : GL (Fin D) ℂ).val
  let M : Matrix (Fin D) (Fin D) ℂ := Xi * Xiᴴ
  have hXinv : Xi * Xm = 1 := Units.inv_mul X
  have hXmul : Xm * Xi = 1 := Units.mul_inv X
  have hMpd : M.PosDef := by
    have hdet : IsUnit Xi.det := (Matrix.isUnit_iff_isUnit_det Xi).mp X⁻¹.isUnit
    exact Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨Matrix.isHermitian_mul_conjTranspose_self Xi,
      fun v hv ↦ by
        have hne : Xiᴴ *ᵥ v ≠ 0 := fun h0 ↦ hv (by
          have h1 := congrArg (Xiᴴ⁻¹ *ᵥ ·) h0
          rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (by
            simpa only [Matrix.det_conjTranspose] using hdet.star),
            Matrix.one_mulVec, Matrix.mulVec_zero] at h1
          exact h1)
        have hstar : star (Xiᴴ *ᵥ v) = star v ᵥ* Xi := by
          ext i; simp [Matrix.mulVec, Matrix.vecMul, dotProduct, mul_comm]
        have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp
          (Matrix.PosDef.one (n := Fin D) (R := ℂ))).2 hne
        rw [Matrix.one_mulVec, hstar] at hpos
        simpa only [M, Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]
          using hpos⟩
  have hUnitalEq : Kraus.transferMap C₂ M = (((‖c‖ ^ 2 : ℝ) : ℂ)⁻¹) • M := by
    have h1 : ((‖c‖ ^ 2 : ℝ) : ℂ) • (Xm * Kraus.transferMap C₂ M * Xmᴴ) = 1 := by
      have hcc : c * star c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
      rw [← hU₁]; simp only [hC, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
        Kraus.transferMap_apply, M, Xi, Xm, Matrix.mul_sum, Matrix.sum_mul, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hcc]; simp only [Matrix.mul_assoc]
    have hXinvH : Xmᴴ * Xiᴴ = 1 := by
      simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_one] using
        congrArg Matrix.conjTranspose hXinv
    have hc2 : (((‖c‖ ^ 2 : ℝ) : ℂ) ≠ 0) := by
      exact_mod_cast (pow_pos (norm_pos_iff.mpr hc) 2).ne'
    have h2 := congrArg (fun Z ↦ (((‖c‖ ^ 2 : ℝ) : ℂ)⁻¹) • (Xi * Z * Xiᴴ)) h1
    simpa only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, inv_mul_cancel₀ hc2, one_smul,
      Matrix.mul_assoc, ← Matrix.mul_assoc Xi Xm, hXinv, Matrix.one_mul, hXinvH, Matrix.mul_one,
      M] using h2
  obtain ⟨τ₂, hτ₂pd, hτ₂fix, _⟩ := exists_faithful_adjoint_fixed_of_isNormal_unital hN₂ hU₂
  have htrPos : 0 < (τ₂ * M).trace :=
    hτ₂pd.trace_mul_pos_of_posSemidef_of_ne_zero hMpd.posSemidef hMpd.isUnit.ne_zero
  have hcNorm : ‖c‖ = 1 := by
    have hpair : (τ₂ * Kraus.transferMap C₂ M).trace = (τ₂ * M).trace := by
      have h := Kraus.trace_mul_mapLM_adjoint C₂ rfl τ₂ M
      simp only [Kraus.mapLM_apply, Kraus.map_apply, Matrix.conjTranspose_conjTranspose] at h
      rwa [show (∑ i, (C₂ i)ᴴ * τ₂ * C₂ i) = τ₂ from hτ₂fix] at h
    rw [hUnitalEq, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul] at hpair
    have hsq : ‖c‖ ^ 2 = 1 := by
      have h1 : (((‖c‖ ^ 2 : ℝ) : ℂ)) = 1 :=
        inv_eq_one.mp (mul_right_cancel₀ htrPos.ne' (by simpa only [one_mul] using hpair))
      exact_mod_cast h1
    nlinarith [norm_nonneg c]
  have hMfix : Kraus.transferMap C₂ M = M := by
    simpa only [hcNorm, one_pow, Complex.ofReal_one, inv_one, one_smul] using hUnitalEq
  have h1C₂ : Kraus.transferMap C₂ 1 = 1 := Kraus.map_one_of_isUnital C₂ hU₂
  have hspan := eq_span_singleton_of_mem_of_finrank_eq_one
    (finrank_transferFixed_eq_one_of_isNormal_unital hN₂ hU₂)
    (Module.End.mem_eigenspace_iff.mpr (by rw [one_smul]; exact h1C₂)) one_ne_zero
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp
    (hspan ▸ Module.End.mem_eigenspace_iff.mpr (by simpa only [one_smul] using hMfix))
  have hr_pos : 0 < r.re ∧ r.im = 0 := by
    have h00 : 0 < M 0 0 := hMpd.diag_pos
    have heq : M 0 0 = r := by
      simp only [← hr, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    rw [heq] at h00; exact ⟨h00.1, h00.2.symm⟩
  let s : ℝ := Real.sqrt r.re
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hr_pos.1
  have hr_eq : r = ((s ^ 2 : ℝ) : ℂ) :=
    Complex.ext (by simp [s, Real.sq_sqrt hr_pos.1.le])
      (hr_pos.2.trans (Complex.ofReal_im _).symm)
  let Umat : Matrix (Fin D) (Fin D) ℂ := (s : ℂ) • Xm
  have hUUH : Umat * Umatᴴ = 1 := by
    have h2 : Xiᴴ * Xmᴴ = 1 := by
      simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_one] using
        congrArg Matrix.conjTranspose hXmul
    have hXX : Xm * M * Xmᴴ = 1 := by
      rw [show Xm * M * Xmᴴ = (Xm * Xi) * (Xiᴴ * Xmᴴ) by simp only [M, Matrix.mul_assoc],
        hXmul, h2, Matrix.one_mul]
    rw [← hr, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hr_eq] at hXX
    simpa only [Umat, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq, Complex.ofReal_pow] using hXX
  have hUH_eq : Umatᴴ = (s : ℂ)⁻¹ • Xi := by
    have h3 : ((s : ℂ)⁻¹ • Xi) * Umat = 1 := by
      simp only [Umat, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hs_pos.ne'), one_smul, hXinv]
    rw [← Matrix.one_mul Umatᴴ, ← h3, Matrix.mul_assoc, hUUH, Matrix.mul_one]
  have hUHU : Umatᴴ * Umat = 1 := by
    rw [hUH_eq]
    simp only [Umat, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hs_pos.ne'), one_smul, hXinv]
  let U : Matrix.unitaryGroup (Fin D) ℂ := ⟨Umat, Matrix.mem_unitaryGroup_iff'.mpr hUHU⟩
  have hCeq : ∀ i, C₁ i = c • (U : Matrix _ _ ℂ) * C₂ i * (U : Matrix _ _ ℂ)ᴴ := fun i ↦ by
    change C₁ i = c • Umat * C₂ i * Umatᴴ
    rw [hC i, hUH_eq]
    simp only [Umat, Xm, Xi, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1; field_simp [Complex.ofReal_ne_zero.mpr hs_pos.ne']
  refine ⟨c, U, hcNorm, hCeq, fun τ₁ τ₂ h1fix h1tr h2fix h2tr ↦ ?_⟩
  refine normalized_adjoint_fixed_unique_of_transfer_fixed_finrank_one C₁
    (finrank_transferFixed_eq_one_of_isNormal_unital hN₁ hU₁) τ₁ h1fix h1tr
    (Umat * τ₂ * Umatᴴ) ?_ ?_
  · have hcc : c * star c = 1 := by
      rw [Complex.star_def, Complex.mul_conj', hcNorm]; simp
    simp only [Kraus.adjointMap_apply, hCeq, Matrix.conjTranspose_mul, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_conjTranspose]
    have hsum : (∑ i, (Umat * (C₂ i)ᴴ * (star c • Umatᴴ)) * (Umat * τ₂ * Umatᴴ) *
          (c • Umat * C₂ i * Umatᴴ)) = Umat * (∑ i, (C₂ i)ᴴ * τ₂ * C₂ i) * Umatᴴ := by
      rw [Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc,
        ← Matrix.mul_assoc Umatᴴ Umat, hUHU, Matrix.one_mul]
      rw [hcc, one_smul]
    have hsum' : (∑ i, Umat * (C₂ i)ᴴ * (star c • Umatᴴ) * (Umat * τ₂ * Umatᴴ) *
        (c • Umat * C₂ i * Umatᴴ)) = Umat * Kraus.adjointMap C₂ τ₂ * Umatᴴ := by
      simpa only [Kraus.adjointMap_apply, Matrix.mul_assoc] using hsum
    simpa only [Matrix.mul_assoc] using hsum'.trans (congrArg (Umat * · * Umatᴴ) h2fix)
  · rw [Matrix.trace_mul_cycle, hUHU, Matrix.one_mul, h2tr]

/-- **Strict mixed-transfer spectral contraction for non-equivalent unital normal blocks:**
if `A` and `B` are unital normal MPS tensors that are not gauge-phase equivalent, then
`Kraus.mixedMapSpectralRadius B A < 1` (by conjugating both to trace-preserving gauge). -/
theorem mixedMapSpectralRadius_lt_one_of_not_gaugePhase_unital {d D₁ D₂ : ℕ}
    [NeZero D₁] [NeZero D₂] {A : MPSTensor d D₁} {B : MPSTensor d D₂}
    (hNA : Kraus.IsNormal A) (hUA : Kraus.IsUnital A)
    (hNB : Kraus.IsNormal B) (hUB : Kraus.IsUnital B)
    (hne : ∀ h : D₁ = D₂, ¬ GaugePhaseEquiv (cast (congrArg (MPSTensor d) h) A) B) :
    Kraus.mixedMapSpectralRadius B A < 1 := by
  obtain ⟨τA, hτA, hτAfix, _⟩ := exists_faithful_adjoint_fixed_of_isNormal_unital hNA hUA
  obtain ⟨τB, hτB, hτBfix, _⟩ := exists_faithful_adjoint_fixed_of_isNormal_unital hNB hUB
  let A' := Kraus.tpGauge A τA; let B' := Kraus.tpGauge B τB
  have hATP : ∑ i, (A' i)ᴴ * A' i = 1 :=
    Kraus.tpGauge_isTP_of_map_conjTranspose_fixedPoint A τA hτA
      (by simpa only [Kraus.mapLM_apply, Kraus.map_apply, Kraus.adjointMap_apply,
        Matrix.conjTranspose_conjTranspose] using hτAfix)
  have hBTP : ∑ i, (B' i)ᴴ * B' i = 1 :=
    Kraus.tpGauge_isTP_of_map_conjTranspose_fixedPoint B τB hτB
      (by simpa only [Kraus.mapLM_apply, Kraus.map_apply, Kraus.adjointMap_apply,
        Matrix.conjTranspose_conjTranspose] using hτBfix)
  have hGA : GaugeEquiv A A' := gaugeEquiv_tpGauge A τA hτA
  have hGB : GaugeEquiv B B' := gaugeEquiv_tpGauge B τB hτB
  have hRad' : Kraus.mixedMapSpectralRadius B' A' < 1 := by
    by_cases hdim : D₂ = D₁
    · have haux : ∀ {E₁ E₂ : ℕ} (X₁ Y₁ : MPSTensor d E₁) (X₂ Y₂ : MPSTensor d E₂)
          (h : E₂ = E₁), GaugeEquiv X₁ Y₁ → GaugeEquiv X₂ Y₂ →
          Kraus.IsNormal X₁ → Kraus.IsNormal X₂ →
          (∑ i, (Y₁ i)ᴴ * Y₁ i = 1) → (∑ i, (Y₂ i)ᴴ * Y₂ i = 1) →
          (∀ h' : E₁ = E₂, ¬ GaugePhaseEquiv (cast (congrArg (MPSTensor d) h') X₁) X₂) →
          Kraus.mixedMapSpectralRadius Y₂ Y₁ < 1 := by
        rintro E₁ _ X₁ Y₁ X₂ Y₂ rfl g₁ g₂ n₁ n₂ tp₁ tp₂ hn
        refine spectralRadius_mixedTransfer_lt_one_of_irreducible_TP Y₂ Y₁
          (isIrreducibleFamily_of_isNormal _ (isNormal_of_gaugeEquiv n₂ g₂))
          (isIrreducibleFamily_of_isNormal _ (isNormal_of_gaugeEquiv n₁ g₁)) tp₂ tp₁ fun hGP ↦
          hn rfl (gaugePhaseEquiv_trans_same_dim g₁.toGaugePhaseEquiv
            (gaugePhaseEquiv_trans_same_dim (gaugePhaseEquiv_symm' hGP) g₂.symm.toGaugePhaseEquiv))
      exact haux A A' B B' hdim hGA hGB hNA hNB hATP hBTP hne
    · exact Kraus.mixedMapSpectralRadius_lt_one_of_dim_ne_of_irreducible_TP B' A'
        (Kraus.isIrreducibleMap_mapLM_of_isIrreducibleFamily _
          (isIrreducibleFamily_of_isNormal _ (isNormal_of_gaugeEquiv hNB hGB)))
        (Kraus.isIrreducibleMap_mapLM_of_isIrreducibleFamily _
          (isIrreducibleFamily_of_isNormal _ (isNormal_of_gaugeEquiv hNA hGA)))
        hBTP hATP hdim
  obtain ⟨PA, hPA⟩ := hGA; obtain ⟨PB, hPB⟩ := hGB
  let PAm : Matrix (Fin D₁) (Fin D₁) ℂ := PA.val
  let PAi : Matrix (Fin D₁) (Fin D₁) ℂ := (PA⁻¹ : GL (Fin D₁) ℂ).val
  let PBm : Matrix (Fin D₂) (Fin D₂) ℂ := PB.val
  let PBi : Matrix (Fin D₂) (Fin D₂) ℂ := (PB⁻¹ : GL (Fin D₂) ℂ).val
  have hPAHAi : PAmᴴ * PAiᴴ = 1 := by
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_one] using
      congrArg Matrix.conjTranspose (Units.inv_mul PA)
  have hPAiHA : PAiᴴ * PAmᴴ = 1 := by
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_one] using
      congrArg Matrix.conjTranspose (Units.mul_inv PA)
  let S : Matrix (Fin D₂) (Fin D₁) ℂ ≃ₗ[ℂ] Matrix (Fin D₂) (Fin D₁) ℂ :=
    { toFun := fun Z ↦ PBm * Z * PAmᴴ
      invFun := fun Z ↦ PBi * Z * PAiᴴ
      map_add' := fun _ _ ↦ by simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun _ _ ↦ by simp
      left_inv := fun Z ↦ by
        have h : PBi * PBm = 1 := Units.inv_mul PB
        simp only [Matrix.mul_assoc, ← Matrix.mul_assoc PBi, h, Matrix.one_mul,
          hPAHAi, Matrix.mul_one]
      right_inv := fun Z ↦ by
        have h : PBm * PBi = 1 := Units.mul_inv PB
        simp only [Matrix.mul_assoc, ← Matrix.mul_assoc PBm, h, Matrix.one_mul,
          hPAiHA, Matrix.mul_one] }
  have hconj : Kraus.mixedMapLM B' A' = S.toLinearMap.comp
      ((Kraus.mixedMapLM B A).comp S.symm.toLinearMap) := by
    apply LinearMap.ext; intro Z
    simp only [LinearMap.comp_apply, Kraus.mixedMapLM_apply, S, LinearMap.coe_mk, AddHom.coe_mk,
      LinearEquiv.symm_mk, hPA, hPB, Matrix.conjTranspose_mul, Matrix.mul_sum, Matrix.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp only [PBm, PBi, PAm, PAi, Matrix.mul_assoc]
  have hspec_eq : spectrum ℂ (Kraus.mixedMapLM B A) = spectrum ℂ (Kraus.mixedMapLM B' A') := by
    have hconj' : Kraus.mixedMapLM B' A' = S.conj (Kraus.mixedMapLM B A) := by
      ext Z i j; simp [hconj]
    rw [hconj']; exact (AlgEquiv.spectrum_eq (S.conjAlgEquiv ℂ) (Kraus.mixedMapLM B A)).symm
  have hradEq : Kraus.mixedMapSpectralRadius B A = Kraus.mixedMapSpectralRadius B' A' := by
    simp only [Kraus.mixedMapSpectralRadius, spectralRadius,
      quasispectrum_eq_spectrum_union_zero, AlgEquiv.spectrum_eq, hspec_eq]
  exact hradEq.trans_lt hRad'

private theorem mpvOverlap_tendsto_zero_of_not_gaugePhase_unital {d D₁ D₂ : ℕ}
    [NeZero D₁] [NeZero D₂] {A : MPSTensor d D₁} {B : MPSTensor d D₂}
    (hNA : Kraus.IsNormal A) (hUA : Kraus.IsUnital A)
    (hNB : Kraus.IsNormal B) (hUB : Kraus.IsUnital B)
    (hne : ∀ h : D₁ = D₂, ¬ GaugePhaseEquiv (cast (congrArg (MPSTensor d) h) A) B) :
    Tendsto (fun N ↦ ⟪mpvState A N, mpvState B N⟫_ℂ) atTop (𝓝 0) := by
  have hRad := mixedMapSpectralRadius_lt_one_of_not_gaugePhase_unital hNA hUA hNB hUB hne
  have hOv := mpvOverlap_tendsto_zero_of_mixedTransferSpectralRadius_lt_one B A
    (by simpa only [Kraus.mixedTransferSpectralRadius, Kraus.mixedMapSpectralRadius] using hRad)
  refine hOv.congr fun N ↦ ?_
  simp only [mpvOverlap, PiLp.inner_apply, mpvState_apply, RCLike.inner_apply]
  exact Finset.sum_congr rfl fun σ _ ↦ by rw [Complex.star_def, mul_comm]

private theorem tendsto_mpvState_of_tendsto_tensor {d k : ℕ}
    {B : ℕ → MPSTensor d k} {b : MPSTensor d k} (hB : Tendsto B atTop (𝓝 b)) (N : ℕ) :
    Tendsto (fun n ↦ mpvState (B n) N) atTop (𝓝 (mpvState b N)) := by
  have hcont : Continuous (fun T : MPSTensor d k ↦ mpvState T N) := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun σ ↦ ?_)
    have heval : ∀ l : List (Fin d), Continuous (fun T : MPSTensor d k ↦ Kraus.evalWord T l) := by
      intro l; induction l with
      | nil => simpa only [Kraus.evalWord_nil] using continuous_const
      | cons a tl ih =>
        have hmul : Continuous (fun T : MPSTensor d k ↦ T a * Kraus.evalWord T tl) :=
          Continuous.mul (continuous_apply a) ih
        simpa only [Kraus.evalWord_cons] using hmul
    exact (continuous_id.matrix_trace).comp (heval (List.ofFn σ))
  exact hcont.continuousAt.tendsto.comp hB

private theorem mem_range_blockPeriodicMpvMapES_of_tendsto {d s : ℕ} {D₀ k : Fin s → ℕ}
    {h : ℕ → MPOTensor.ChainOperator d 2} {h₀ : MPOTensor.ChainOperator d 2}
    (hHerm : ∀ n, (h n).IsHermitian) (hHerm₀ : h₀.IsHermitian)
    (hLim : Tendsto h atTop (𝓝 h₀))
    {A₀ : ∀ y : Fin s, MPSTensor d (D₀ y)} (hA₀GS : IsMultiBlockGroundSpace h₀ A₀)
    {B : ℕ → ∀ x : Fin s, MPSTensor d (k x)} (hBGS : ∀ n, IsMultiBlockGroundSpace (h n) (B n))
    {b : ∀ x : Fin s, MPSTensor d (k x)} (hbLim : ∀ x, Tendsto (fun n ↦ B n x) atTop (𝓝 (b x)))
    (x : Fin s) {N : ℕ} (hN : 2 ≤ N) :
    mpvState (b x) N ∈ (blockPeriodicMpvMapES A₀ N).range := by
  have : NeZero N := ⟨by omega⟩
  obtain ⟨E₀, hE₀Spec, hE₀Min, hE₀Range⟩ := hA₀GS N hN
  choose En _ hEnMin hEnRange using fun n ↦ hBGS n N hN
  have hker := TNLean.MPS.HermitianGroundLineLimit.mem_groundSpace_of_tendsto_isHermitian
    ((Interaction.continuous_hamiltonian_translationInvariant 2 N).continuousAt.tendsto.comp hLim)
    (fun n ↦ Interaction.isHermitian_hamiltonian
      (Interaction.isHermitian_translationInvariant_term (hHerm n)))
    (Interaction.isHermitian_hamiltonian
      (Interaction.isHermitian_translationInvariant_term hHerm₀))
    hEnMin hE₀Spec hE₀Min (tendsto_mpvState_of_tendsto_tensor (hbLim x) N) fun n ↦ by
      have hmem : mpvState (B n x) N ∈ ManyBody.groundSpace
          (Interaction.translationInvariant N (h n)).hamiltonian (En n) := by
        rw [hEnRange n]; refine ⟨EuclideanSpace.single x 1, ?_⟩
        ext σ; simp [blockPeriodicMpvMapES_apply, EuclideanSpace.single, PiLp.single_apply]
      rw [LinearMap.mem_ker, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
        Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply, sub_eq_zero]
      exact ManyBody.mem_groundSpace_iff.mp hmem
  rw [← hE₀Range, ManyBody.mem_groundSpace_iff]
  rw [LinearMap.mem_ker, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply, sub_eq_zero] at hker
  exact hker

private theorem limit_block_compression_props {d k E : ℕ} [NeZero k]
    {B : ℕ → MPSTensor d k} (hBNorm : ∀ n, Kraus.IsNormal (B n)) (hBU : ∀ n, Kraus.IsUnital (B n))
    {σs : ℕ → Matrix (Fin k) (Fin k) ℂ} (hσFix : ∀ n, Kraus.adjointMap (B n) (σs n) = σs n)
    (hσTr : ∀ n, (σs n).trace = 1)
    {b : MPSTensor d k} {τ : Matrix (Fin k) (Fin k) ℂ}
    (hbLim : Tendsto B atTop (𝓝 b)) (hτLim : Tendsto σs atTop (𝓝 τ)) (hτPSD : τ.PosSemidef)
    {K : Matrix (Fin k) (Fin E) ℂ} (hK : K.IsIsometry) (hSupport : K * Kᴴ = hτPSD.supportProj)
    {C : MPSTensor d E} (hC : ∀ i, C i = Kᴴ * b i * K)
    {q : ℝ} (hq1 : q < 1)
    (hSpecB : ∀ n, ∀ z ∈ spectrum ℂ (Kraus.transferMap (B n)), z ≠ 1 → ‖z‖ ≤ q) :
    0 < E ∧ Kraus.IsNormal C ∧ Kraus.IsUnital C ∧ Kraus.IsUnital b ∧
      Kraus.adjointMap b τ = τ ∧ τ.trace = 1 ∧
      Module.finrank ℂ (Module.End.eigenspace (Kraus.transferMap b) 1) = 1 ∧
      (∀ z ∈ spectrum ℂ (Kraus.transferMap b), z ≠ 1 → ‖z‖ ≤ q) := by
  have hbU : Kraus.IsUnital b := tendsto_nhds_unique
    (tendsto_finsetSum _ fun i _ ↦ (tendsto_pi_nhds.mp hbLim i).mul
      (continuous_id.matrix_conjTranspose.continuousAt.tendsto.comp (tendsto_pi_nhds.mp hbLim i)))
    (tendsto_const_nhds.congr fun n ↦ (hBU n).symm)
  have hτFix : Kraus.adjointMap b τ = τ := tendsto_nhds_unique
    (tendsto_finsetSum _ fun i _ ↦
      ((continuous_id.matrix_conjTranspose.continuousAt.tendsto.comp
        (tendsto_pi_nhds.mp hbLim i)).mul hτLim).mul (tendsto_pi_nhds.mp hbLim i))
    (hτLim.congr fun n ↦ (hσFix n).symm)
  have hτTr : τ.trace = 1 := tendsto_nhds_unique
    (continuous_id.matrix_trace.continuousAt.tendsto.comp hτLim)
    (tendsto_const_nhds.congr fun n ↦ (hσTr n).symm)
  let f : ℕ → Matrix (Fin k) (Fin k) ℂ →L[ℂ] Matrix (Fin k) (Fin k) ℂ :=
    fun n ↦ (Kraus.transferMap (B n)).toContinuousLinearMap
  let f₀ : Matrix (Fin k) (Fin k) ℂ →L[ℂ] Matrix (Fin k) (Fin k) ℂ :=
    (Kraus.transferMap b).toContinuousLinearMap
  have hcont : Continuous (fun A : MPSTensor d k ↦ (Kraus.transferMap A).toContinuousLinearMap) :=
    continuous_clm_apply.mpr fun Z ↦ by
      change Continuous (fun A : MPSTensor d k ↦ ∑ i : Fin d, A i * Z * (A i)ᴴ)
      exact continuous_finsetSum Finset.univ fun i _ ↦
        ((continuous_apply i).mul continuous_const).mul
          (continuous_id.matrix_conjTranspose.comp (continuous_apply i))
  have hf : Tendsto f atTop (𝓝 f₀) := hcont.continuousAt.tendsto.comp hbLim
  have hSimple : ∀ n, (f n : Module.End ℂ (Matrix (Fin k) (Fin k) ℂ)).charpoly.rootMultiplicity
      1 = 1 := fun n ↦ simple_fixedEigenvalue_of_unital_positive _
    (Kraus.isPositiveMap_mapLM _) (Kraus.map_one_of_isUnital _ (hBU n))
    (finrank_transferFixed_eq_one_of_isNormal_unital (hBNorm n) (hBU n))
  have hFix1 : ∀ n, f n 1 = 1 := fun n ↦ Kraus.map_one_of_isUnital _ (hBU n)
  have hDim : Module.finrank ℂ (Module.End.eigenspace (Kraus.transferMap b) 1) = 1 := by
    have hEq := ContinuousLinearMap.eigenspace_one_limit_eq_span_of_uniform_spectrum_bound
      f f₀ hf (1 : Matrix (Fin k) (Fin k) ℂ) one_ne_zero hFix1 hSimple q hq1 hSpecB
    change Module.End.eigenspace (Kraus.transferMap b) 1 =
      Submodule.span ℂ {(1 : Matrix (Fin k) (Fin k) ℂ)} at hEq
    rw [hEq]; exact finrank_span_singleton one_ne_zero
  have hSpecb := ContinuousLinearMap.spectrum_limit_norm_le_of_uniform_nontrivial_bound
    f f₀ hf 1 one_ne_zero hFix1 hSimple q hSpecB
  have hEpos : 0 < E := Matrix.supportFrame_dimension_pos_of_trace_one K τ hτPSD hSupport hτTr
  have huniq := normalized_adjoint_fixed_unique_of_transfer_fixed_finrank_one b hDim τ hτFix hτTr
  obtain ⟨hCU, _, _, _, _⟩ := prepare_stationary_support_compression
    b C K hK hC hbU τ hτPSD hSupport hτFix hτTr huniq
  have hCN : IsNormalTensor C := isNormalTensor_of_unital_stationary_support_compression
    b C K hK hC hbU τ hτPSD hSupport hτFix hτTr huniq q hq1 hSpecb
  exact ⟨hEpos, hCN.isNormal, hCU, hbU, hτFix, hτTr, hDim, hSpecb⟩

/-- **Existence and uniqueness of unitary limit-block matching:** along a sequence of gapped
multi-block ground-space tensors `B n x → b x` with adjoint stationary states `σs n x → τ x`,
a uniform non-unit transfer bound `q < 1`, and support compressions `C x i = (K x)ᴴ * b x i * K x`,
every `C x` is normal and unitarily gauge-phase equivalent to a unique block `A₀ (σ x)` of the
limit ground-space basis `A₀`.
Source: SPC11, `arXiv:1010.3732`, §II.F & Appendix C (lines 2653–2717). -/
theorem exists_limit_block_match_of_groundSpace {d s : ℕ} {D₀ k E : Fin s → ℕ}
    (hD₀ : ∀ y, 0 < D₀ y) (hk : ∀ x, 0 < k x)
    {h : ℕ → MPOTensor.ChainOperator d 2} {h₀ : MPOTensor.ChainOperator d 2}
    (hHerm : ∀ n, (h n).IsHermitian) (hHerm₀ : h₀.IsHermitian)
    (hLim : Tendsto h atTop (𝓝 h₀))
    {A₀ : ∀ y : Fin s, MPSTensor d (D₀ y)}
    (hA₀Norm : ∀ y, Kraus.IsNormal (A₀ y)) (hA₀U : ∀ y, Kraus.IsUnital (A₀ y))
    (hA₀Sep : BlocksNotGaugePhaseEquiv A₀) (hA₀GS : IsMultiBlockGroundSpace h₀ A₀)
    {B : ℕ → ∀ x : Fin s, MPSTensor d (k x)}
    (hBNorm : ∀ n x, Kraus.IsNormal (B n x)) (hBU : ∀ n x, Kraus.IsUnital (B n x))
    (hBGS : ∀ n, IsMultiBlockGroundSpace (h n) (B n))
    {σs : ℕ → ∀ x : Fin s, Matrix (Fin (k x)) (Fin (k x)) ℂ}
    (hσFix : ∀ n x, Kraus.adjointMap (B n x) (σs n x) = σs n x)
    (hσTr : ∀ n x, (σs n x).trace = 1)
    {b : ∀ x : Fin s, MPSTensor d (k x)}
    {τ : ∀ x : Fin s, Matrix (Fin (k x)) (Fin (k x)) ℂ}
    (hbLim : ∀ x, Tendsto (fun n ↦ B n x) atTop (𝓝 (b x)))
    (hτLim : ∀ x, Tendsto (fun n ↦ σs n x) atTop (𝓝 (τ x)))
    (hτPSD : ∀ x, (τ x).PosSemidef)
    {K : ∀ x : Fin s, Matrix (Fin (k x)) (Fin (E x)) ℂ}
    (hK : ∀ x, (K x).IsIsometry)
    (hSupport : ∀ x, K x * (K x)ᴴ = (hτPSD x).supportProj)
    {C : ∀ x : Fin s, MPSTensor d (E x)}
    (hC : ∀ x i, C x i = (K x)ᴴ * b x i * K x)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hSpecB : ∀ n x, ∀ z ∈ spectrum ℂ (Kraus.transferMap (B n x)), z ≠ 1 → ‖z‖ ≤ q) :
    (∀ x, 0 < E x ∧ Kraus.IsNormal (C x) ∧ Kraus.IsUnital (C x) ∧ Kraus.IsUnital (b x) ∧
      Kraus.adjointMap (b x) (τ x) = τ x ∧ (τ x).trace = 1 ∧
      Module.finrank ℂ (Module.End.eigenspace (Kraus.transferMap (b x)) 1) = 1 ∧
      (∀ z ∈ spectrum ℂ (Kraus.transferMap (b x)), z ≠ 1 → ‖z‖ ≤ q)) ∧
    ∃ (σ : Fin s → Fin s) (hdim : ∀ x, E x = D₀ (σ x))
      (ω : Fin s → ℂ) (U : ∀ x, Matrix.unitaryGroup (Fin (D₀ (σ x))) ℂ),
      (∀ x, ‖ω x‖ = 1) ∧
      (∀ x i, cast (congrArg (MPSTensor d) (hdim x)) (C x) i =
        ω x • (U x : Matrix _ _ ℂ) * A₀ (σ x) i * (U x : Matrix _ _ ℂ)ᴴ) := by
  classical
  have : ∀ y, NeZero (D₀ y) := fun y ↦ ⟨(hD₀ y).ne'⟩
  have : ∀ x, NeZero (k x) := fun x ↦ ⟨(hk x).ne'⟩
  have hbProps : ∀ x, 0 < E x ∧ Kraus.IsNormal (C x) ∧ Kraus.IsUnital (C x) ∧
      Kraus.IsUnital (b x) ∧ Kraus.adjointMap (b x) (τ x) = τ x ∧ (τ x).trace = 1 ∧
      Module.finrank ℂ (Module.End.eigenspace (Kraus.transferMap (b x)) 1) = 1 ∧
      (∀ z ∈ spectrum ℂ (Kraus.transferMap (b x)), z ≠ 1 → ‖z‖ ≤ q) := fun x ↦
    limit_block_compression_props (fun n ↦ hBNorm n x) (fun n ↦ hBU n x)
      (fun n ↦ hσFix n x) (fun n ↦ hσTr n x) (hbLim x) (hτLim x) (hτPSD x)
      (hK x) (hSupport x) (hC x) hq1 (fun n ↦ hSpecB n x)
  refine ⟨hbProps, ?_⟩
  have hA₀Self : ∀ y, Tendsto (fun N ↦ ⟪mpvState (A₀ y) N, mpvState (A₀ y) N⟫_ℂ) atTop (𝓝 1) :=
    fun y ↦ by
      obtain ⟨τy, hτy, hτyfix, _⟩ := exists_faithful_adjoint_fixed_of_isNormal_unital
        (hA₀Norm y) (hA₀U y)
      have hTP : ∑ i, (Kraus.tpGauge (A₀ y) τy i)ᴴ * Kraus.tpGauge (A₀ y) τy i = 1 :=
        Kraus.tpGauge_isTP_of_map_conjTranspose_fixedPoint (A₀ y) τy hτy
          (by simpa only [Kraus.mapLM_apply, Kraus.map_apply, Kraus.adjointMap_apply,
            Matrix.conjTranspose_conjTranspose] using hτyfix)
      have hG := gaugeEquiv_tpGauge (A₀ y) τy hτy
      have hNT : IsNormalTensor (A₀ y) := IsNormalTensor.of_gaugeEquiv
        (isNormalTensor_of_isNormal_leftCanonical _ (isNormal_of_gaugeEquiv (hA₀Norm y) hG) hTP) hG
      exact hNT.selfOverlap_tendsto_one.congr fun N ↦ by
        simp only [mpvOverlap, PiLp.inner_apply, mpvState_apply, RCLike.inner_apply]
        exact Finset.sum_congr rfl fun _ _ ↦ by rw [Complex.star_def, mul_comm]
  have hA₀NormLim : ∀ y, Tendsto (fun N ↦ ‖mpvState (A₀ y) N‖) atTop (𝓝 1) := fun y ↦ by
    have hsqrt : Tendsto (fun N ↦ Real.sqrt (⟪mpvState (A₀ y) N, mpvState (A₀ y) N⟫_ℂ).re)
        atTop (𝓝 1) := by
      simpa only [Function.comp_def, Complex.one_re, Real.sqrt_one] using
        (Real.continuous_sqrt.comp Complex.continuous_re).continuousAt.tendsto.comp (hA₀Self y)
    exact hsqrt.congr fun N ↦ by
      rw [inner_self_eq_norm_sq_to_K]; simp [← Complex.ofReal_pow, Real.sqrt_sq (norm_nonneg _)]
  let GA : ℕ → Matrix (Fin s) (Fin s) ℂ :=
    fun N y z ↦ ⟪mpvState (A₀ y) N, mpvState (A₀ z) N⟫_ℂ
  have hGA_tend : Tendsto GA atTop (𝓝 1) := by
    refine tendsto_pi_nhds.mpr fun y ↦ tendsto_pi_nhds.mpr fun z ↦ ?_
    by_cases hyz : y = z
    · subst hyz; simpa only [Matrix.one_apply_eq] using hA₀Self y
    · simp only [Matrix.one_apply_ne hyz]
      exact mpvOverlap_tendsto_zero_of_not_gaugePhase_unital (hA₀Norm y) (hA₀U y)
        (hA₀Norm z) (hA₀U z) fun hdim ↦ hA₀Sep y z hyz hdim
  have hGA_det : Tendsto (fun N ↦ (GA N).det) atTop (𝓝 1) := by
    simpa only [Function.comp_def, id_eq, Matrix.det_one] using
      continuous_id.matrix_det.continuousAt.tendsto.comp hGA_tend
  have hGA_inv : Tendsto (fun N ↦ (GA N)⁻¹) atTop (𝓝 1) := by
    simpa only [Matrix.inv_def, Ring.inverse_eq_inv', Function.comp_def, id_eq, inv_one,
      Matrix.adjugate_one, one_smul] using
      (hGA_det.inv₀ one_ne_zero).smul
        (continuous_id.matrix_adjugate.continuousAt.tendsto.comp hGA_tend)
  have hMatch : ∀ x : Fin s, ∃ (y : Fin s) (hdim : E x = D₀ y) (ω : ℂ)
      (U : Matrix.unitaryGroup (Fin (D₀ y)) ℂ), ‖ω‖ = 1 ∧
        ∀ i, cast (congrArg (MPSTensor d) hdim) (C x) i =
          ω • (U : Matrix _ _ ℂ) * A₀ y i * (U : Matrix _ _ ℂ)ᴴ := fun x ↦ by
    obtain ⟨hEpos, hCN, hCU, hbU, hτFix, hτTr, hbDim, hbSpec⟩ := hbProps x
    have : NeZero (E x) := ⟨hEpos.ne'⟩
    have hex : ∃ (y : Fin s) (hdim : E x = D₀ y),
        GaugePhaseEquiv (cast (congrArg (MPSTensor d) hdim) (C x)) (A₀ y) := by
      by_contra! hno
      have hInv := Kraus.lowerZero_of_posSemidef_fixedPoint (fun i ↦ (b x i)ᴴ) (τ x) (hτPSD x)
        (by simpa only [Kraus.map_apply, Matrix.conjTranspose_conjTranspose,
          Kraus.adjointMap_apply] using hτFix)
      have hP : IsOrthogonalProjection (K x * (K x)ᴴ) := by
        simpa only [Kraus.stationaryProj, ← hSupport x] using hInv.1
      have hUpper : ∀ i, (K x * (K x)ᴴ) * b x i * (1 - K x * (K x)ᴴ) = 0 := fun i ↦ by
        simpa only [Kraus.stationaryProj, ← hSupport x, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_conjTranspose,
          Matrix.conjTranspose_zero, Matrix.mul_assoc] using
            congrArg Matrix.conjTranspose (hInv.2 i)
      have hPne : K x * (K x)ᴴ ≠ 0 := by
        rw [hSupport x]
        exact (hτPSD x).supportProj_ne_zero_of_ne_zero fun h0 ↦ by
          rw [h0, Matrix.trace_zero] at hτTr; exact zero_ne_one hτTr
      let R : MPSTensor d (k x) := fun i ↦ (1 - K x * (K x)ᴴ) * b x i * (1 - K x * (K x)ᴴ)
      have hRlim := norm_mpvState_transientCorner_tendsto_zero_of_transfer_spectrum (b x) hbU hbDim
        (K x * (K x)ᴴ) hP hPne hUpper q hq0 hq1 hbSpec
      have hInnerZero : ∀ y : Fin s,
          Tendsto (fun N ↦ ⟪mpvState (A₀ y) N, mpvState (b x) N⟫_ℂ) atTop (𝓝 0) := fun y ↦ by
        have hSym : ∀ {n₁ n₂ : ℕ} (h : n₁ = n₂) (X : MPSTensor d n₁) (Y : MPSTensor d n₂),
            GaugePhaseEquiv (cast (congrArg (MPSTensor d) h) X) Y →
            GaugePhaseEquiv (cast (congrArg (MPSTensor d) h.symm) Y) X := by
          rintro n₁ _ rfl X Y h; exact gaugePhaseEquiv_symm' h
        have hCzero := mpvOverlap_tendsto_zero_of_not_gaugePhase_unital (hA₀Norm y) (hA₀U y) hCN hCU
          fun hdim hGP ↦ hno y hdim.symm (hSym hdim (A₀ y) (C x) hGP)
        have hRzero : Tendsto (fun N ↦ ⟪mpvState (A₀ y) N, mpvState R N⟫_ℂ) atTop (𝓝 0) :=
          squeeze_zero_norm (fun N ↦ norm_inner_le_norm (𝕜 := ℂ) (mpvState (A₀ y) N)
            (mpvState R N)) (by simpa only [mul_zero] using (hA₀NormLim y).mul hRlim)
        have hSum0 : Tendsto (fun N ↦ ⟪mpvState (A₀ y) N, mpvState (C x) N⟫_ℂ +
            ⟪mpvState (A₀ y) N, mpvState R N⟫_ℂ) atTop (𝓝 0) := by
          simpa only [add_zero] using hCzero.add hRzero
        refine hSum0.congr' ((eventually_ge_atTop 1).mono fun N hN ↦ ?_)
        have hsplit : mpvState (b x) N = mpvState (C x) N + mpvState R N := by
          apply PiLp.ext; intro σ
          simpa only [PiLp.add_apply, mpvState_apply] using
            mpv_eq_compression_add_transient_of_upperZero (b x) (C x) (K x) (hK x) (hC x)
              hUpper hN σ
        dsimp only; rw [hsplit, inner_add_right]
      have hbnormZero : Tendsto (fun N ↦ ‖mpvState (b x) N‖) atTop (𝓝 0) := by
        let coeff : ℕ → Fin s → ℂ :=
          fun N ↦ (GA N)⁻¹ *ᵥ fun z ↦ ⟪mpvState (A₀ z) N, mpvState (b x) N⟫_ℂ
        have hcoeff0 : ∀ y, Tendsto (fun N ↦ coeff N y) atTop (𝓝 0) := fun y ↦ by
          dsimp only [coeff, Matrix.mulVec, dotProduct]
          simpa only [mul_zero, Finset.sum_const_zero] using
            tendsto_finsetSum Finset.univ fun z _ ↦
              (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hGA_inv y) z).mul (hInnerZero z)
        have hbound : Tendsto (fun N ↦ ∑ y : Fin s, ‖coeff N y‖ * ‖mpvState (A₀ y) N‖)
            atTop (𝓝 0) := by
          simpa only [norm_zero, zero_mul, Finset.sum_const_zero] using
            tendsto_finsetSum Finset.univ fun y _ ↦ (hcoeff0 y).norm.mul (hA₀NormLim y)
        refine squeeze_zero_norm' ?_ hbound
        filter_upwards [eventually_ge_atTop 2, hGA_det.eventually_ne one_ne_zero] with N hN hdet
        obtain ⟨c, hc⟩ := mem_range_blockPeriodicMpvMapES_of_tendsto hHerm hHerm₀ hLim
          hA₀GS hBGS hbLim x hN
        have hbeq : mpvState (b x) N = ∑ y : Fin s, c y • mpvState (A₀ y) N := by
          rw [← hc]; apply PiLp.ext; intro σ; change (blockPeriodicMpvMapES A₀ N c) σ = _
          rw [blockPeriodicMpvMapES_apply]; simp [mpvState_apply]
        have hGc : GA N *ᵥ WithLp.ofLp c = fun z ↦ ⟪mpvState (A₀ z) N, mpvState (b x) N⟫_ℂ := by
          funext z; simp only [Matrix.mulVec, dotProduct, GA, hbeq, inner_sum, inner_smul_right]
          exact Finset.sum_congr rfl fun y _ ↦ mul_comm _ _
        have hceq : WithLp.ofLp c = coeff N := by
          dsimp only [coeff]; rw [← hGc, Matrix.mulVec_mulVec,
            Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mulVec]
        rw [Real.norm_of_nonneg (norm_nonneg _), hbeq]
        calc ‖∑ y : Fin s, c y • mpvState (A₀ y) N‖
            ≤ ∑ y : Fin s, ‖c y • mpvState (A₀ y) N‖ := norm_sum_le _ _
          _ = ∑ y : Fin s, ‖coeff N y‖ * ‖mpvState (A₀ y) N‖ :=
              Finset.sum_congr rfl fun y _ ↦ by
                rw [norm_smul]; exact congrArg (‖·‖ * _) (congrFun hceq y)
      exact zero_ne_one (tendsto_nhds_unique hbnormZero
        (norm_mpvState_tendsto_one_of_transfer_spectrum (b x) hbU hbDim q hq0 hq1 hbSpec))
    obtain ⟨y, hdim, hGP⟩ := hex
    have hCast : ∀ {n₁ n₂ : ℕ} (h : n₁ = n₂) (T : MPSTensor d n₁),
        (Kraus.IsNormal T → Kraus.IsNormal (cast (congrArg (MPSTensor d) h) T)) ∧
        (Kraus.IsUnital T → Kraus.IsUnital (cast (congrArg (MPSTensor d) h) T)) := by
      rintro n₁ _ rfl T; exact ⟨id, id⟩
    obtain ⟨ω, U, hω, hU, _⟩ := exists_unitary_unitPhase_of_gaugePhaseEquiv_isNormal_unital
      ((hCast hdim (C x)).1 hCN) ((hCast hdim (C x)).2 hCU) (hA₀Norm y) (hA₀U y) hGP
    exact ⟨y, hdim, ω, U, hω, hU⟩
  choose σ hdim ω U hω hU using hMatch
  exact ⟨σ, hdim, ω, U, hω, hU⟩


end MPSTensor.MPOSymmetry
