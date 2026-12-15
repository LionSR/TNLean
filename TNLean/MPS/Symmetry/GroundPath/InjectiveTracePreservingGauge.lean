/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.Transfer.Correlation.EntanglementSpectrum
import TNLean.MPS.Symmetry.GappedPath.ExactMPSGappedPhase
import TNLean.MPS.Tensor.Gauge.TPGauge
import TNLean.MPS.FundamentalTheorem.SectorBNT.NormalGauge

/-!
# Trace-preserving gauges of unital injective tensors

The faithful adjoint fixed point of an actual unital injective tensor
supplies the existing square-root TP gauge. It preserves one-site
injectivity, every positive-length periodic ray and the actual transfer
spectrum. The resulting TP injective tensor has an actual normalized
positive-definite stationary density, derived by primitive Perron--Frobenius
theory rather than supplied as extra input.

Source: arXiv:quant-ph/0608197, Theorem Th:TIcanonical, proof lines 827–832;
arXiv:2307.01696, the canonical gauge preceding equation (5);
SPC11, arXiv:1010.3732, Section II.F, lines 929–953.
-/

open MPTensor

noncomputable section

open scoped Matrix BigOperators ComplexOrder MatrixOrder

namespace MPSTensor

variable {d D : ℕ} [NeZero D]

/-- A one-site injective TP tensor has a normalized faithful stationary
density, obtained from its actual primitive transfer map. No density or
spectral-gap hypothesis is supplied. Source: arXiv:2307.01696, the gauge
preceding equation (5); arXiv:0909.5347, Proposition 3. -/
theorem exists_posDef_fixedPoint_trace_one_of_isInjective_isTP
    {B : MPSTensor d D} (hB : Kraus.IsInjective B)
    (hTP : ∑ i, (B i)ᴴ * B i = 1) :
    ∃ ρ : Matrix (Fin D) (Fin D) ℂ,
      ρ.PosDef ∧ Kraus.mapLM B ρ = ρ ∧ Matrix.trace ρ = 1 := by
  obtain ⟨ρ, hρ, hfix⟩ := exists_posDef_fixedPoint_of_isNormal B hTP hB.isNormal
  have htr : 0 < Matrix.trace ρ := hρ.trace_pos
  refine ⟨(Matrix.trace ρ)⁻¹ • ρ, hρ.smul (inv_pos.mpr htr), ?_, ?_⟩
  · rw [map_smul, hfix]
  · rw [Matrix.trace_smul, smul_eq_mul, inv_mul_cancel₀ htr.ne']

/-- Unital injectivity gives an actual TP bond gauge with a derived
normalized faithful stationary density. The gauge preserves one-site
injectivity, all positive-length periodic rays and the transfer spectrum,
without rescaling the tensor or assuming any of these conclusions.
Source: arXiv:quant-ph/0608197, Theorem Th:TIcanonical, proof lines 827–832;
arXiv:2307.01696, the gauge preceding equation (5); SPC11,
arXiv:1010.3732, Section II.F, lines 929–953. -/
theorem exists_tpGauge_of_isInjective_unital
    {A : MPSTensor d D} (hA : Kraus.IsInjective A) (hUnital : Kraus.IsUnital A) :
    ∃ (B : MPSTensor d D) (ρ : Matrix (Fin D) (Fin D) ℂ),
      GaugeEquiv A B ∧ Kraus.IsInjective B ∧
        (∑ i, (B i)ᴴ * B i = 1) ∧
        ρ.PosDef ∧ Kraus.mapLM B ρ = ρ ∧ Matrix.trace ρ = 1 ∧
        SamePositiveMpvRay A B ∧
        spectrum ℂ (Kraus.mapLM A) = spectrum ℂ (Kraus.mapLM B) := by
  have hNorm : Kraus.mapLM A 1 = 1 := by
    simpa only [Kraus.transferMap_apply, Matrix.mul_one] using
      (show ∑ i, A i * (A i)ᴴ = 1 from hUnital)
  obtain ⟨Λ, hΛ, hΛfix⟩ := exists_posDef_adjoint_fixedPoint_of_isInjective_unital hA hNorm
  let B := Kraus.tpGauge A Λ
  have hTP : ∑ i, (B i)ᴴ * B i = 1 :=
    Kraus.tpGauge_isTP_of_map_conjTranspose_fixedPoint A Λ hΛ hΛfix
  have hGauge : GaugeEquiv A B := gaugeEquiv_tpGauge A Λ hΛ
  have hB : Kraus.IsInjective B := isInjective_of_gaugeEquiv hA hGauge
  obtain ⟨ρ, hρ, hfix, htr⟩ :=
    exists_posDef_fixedPoint_trace_one_of_isInjective_isTP hB hTP
  refine ⟨B, ρ, hGauge, hB, hTP, hρ, hfix, htr, ?_, ?_⟩
  · intro N _hN
    have hmpv : (mpv A : Cfg d N → ℂ) = mpv B :=
      funext fun σ ↦ hGauge.sameMPV N σ
    rw [hmpv]
  · ext μ
    simpa only [Module.End.hasEigenvalue_iff_mem_spectrum] using
      hasEigenvalue_transferMap_iff_of_gaugeEquiv hGauge μ

/-- A unital normal tensor admits a normalized positive-definite fixed point of its
adjoint Kraus map. -/
theorem exists_faithful_adjoint_density_of_isNormal_unital
    {A : MPSTensor d D} (hA : Kraus.IsNormal A) (hAU : Kraus.IsUnital A) :
    ∃ σ : Matrix (Fin D) (Fin D) ℂ,
      σ.PosDef ∧ σ.trace = 1 ∧ Kraus.adjointMap A σ = σ := by
  have hIrr : Kraus.IsIrreducibleFamily A := isIrreducibleFamily_of_isNormal A hA
  have hLetter : ∃ i, A i ≠ 0 := by
    by_contra! hZero
    have hOne := Kraus.map_one_of_isUnital A hAU
    simp only [Kraus.map_apply, hZero, Matrix.zero_mul, Finset.sum_const_zero] at hOne
    exact one_ne_zero hOne.symm
  obtain ⟨Λ, r, hΛ, _, hEig⟩ := Kraus.exists_posDef_adjoint_eigenvector A
    (Kraus.isIrreducibleMap_mapLM_of_isIrreducibleFamily A hIrr) hLetter
  have hTrace := Kraus.trace_mul_mapLM_adjoint A rfl Λ 1
  have hNorm : Kraus.mapLM A 1 = 1 := Kraus.map_one_of_isUnital A hAU
  have hPos : 0 < Λ.trace := hΛ.trace_pos
  have hr : (r : ℂ) = 1 := mul_right_cancel₀ hPos.ne' (by
    simpa [hNorm, hEig, Matrix.trace_smul, smul_eq_mul] using hTrace.symm)
  have hFix : Kraus.adjointMap A Λ = Λ := by
    simpa only [Kraus.mapLM_apply, Kraus.map_apply, Kraus.adjointMap_apply,
      Matrix.conjTranspose_conjTranspose, hr, one_smul] using hEig
  refine ⟨(Λ.trace)⁻¹ • Λ, hΛ.smul (inv_pos.mpr hPos), ?_, ?_⟩
  · rw [Matrix.trace_smul, smul_eq_mul, inv_mul_cancel₀ hPos.ne']
  · rw [Kraus.adjointMap_smul, hFix]

/-- A unital normal tensor admits a trace-preserving gauge with a derived positive
injectivity length, a normalized positive-definite stationary density, the same
positive-length periodic rays, and the same transfer spectrum.
Source: arXiv:quant-ph/0608197, Theorem `Th:TIcanonical`, lines 827–832;
SPC11, arXiv:1010.3732, Section II.F. -/
theorem exists_tpGauge_of_isNormal_unital
    {A : MPSTensor d D} (hA : Kraus.IsNormal A) (hAU : Kraus.IsUnital A) :
    ∃ (B : MPSTensor d D) (ρ : Matrix (Fin D) (Fin D) ℂ) (L : ℕ),
      0 < L ∧ Kraus.IsNBlkInjective B L ∧ (∑ i, (B i)ᴴ * B i = 1) ∧
      ρ.PosDef ∧ Kraus.mapLM B ρ = ρ ∧ Matrix.trace ρ = 1 ∧
      SamePositiveMpvRay A B ∧
      spectrum ℂ (Kraus.mapLM A) = spectrum ℂ (Kraus.mapLM B) := by
  obtain ⟨Λ, hΛ, _, hΛfix⟩ := exists_faithful_adjoint_density_of_isNormal_unital hA hAU
  have hΛfix' : Kraus.map (fun i ↦ (A i)ᴴ) Λ = Λ := by
    simpa only [Kraus.map_apply, Matrix.conjTranspose_conjTranspose,
      Kraus.adjointMap_apply] using hΛfix
  let B := Kraus.tpGauge A Λ
  have hTP : ∑ i, (B i)ᴴ * B i = 1 :=
    Kraus.tpGauge_isTP_of_map_conjTranspose_fixedPoint A Λ hΛ hΛfix'
  have hGauge : GaugeEquiv A B := gaugeEquiv_tpGauge A Λ hΛ
  have hB : Kraus.IsNormal B := isNormal_of_gaugeEquiv hA hGauge
  obtain ⟨L, hL, hBInj⟩ : ∃ L, 0 < L ∧ Kraus.IsNBlkInjective B L := by
    obtain ⟨N₀, hN₀⟩ :=
      Filter.eventually_atTop.mp ((Kraus.isNormal_iff_eventually_isNBlkInjective B).mp hB)
    exact ⟨N₀ + 1, Nat.succ_pos N₀, hN₀ (N₀ + 1) (Nat.le_succ N₀)⟩
  obtain ⟨ρ, hρ, hfix⟩ := exists_posDef_fixedPoint_of_isNormal B hTP hB
  have htr : 0 < Matrix.trace ρ := hρ.trace_pos
  refine ⟨B, (Matrix.trace ρ)⁻¹ • ρ, L, hL, hBInj, hTP, hρ.smul (inv_pos.mpr htr), ?_, ?_, ?_, ?_⟩
  · rw [map_smul, hfix]
  · rw [Matrix.trace_smul, smul_eq_mul, inv_mul_cancel₀ htr.ne']
  · intro N _hN
    have hmpv : (mpv A : Cfg d N → ℂ) = mpv B := funext fun σ ↦ hGauge.sameMPV N σ
    rw [hmpv]
  · ext μ
    simpa only [Module.End.hasEigenvalue_iff_mem_spectrum] using
      hasEigenvalue_transferMap_iff_of_gaugeEquiv hGauge μ

end MPSTensor
