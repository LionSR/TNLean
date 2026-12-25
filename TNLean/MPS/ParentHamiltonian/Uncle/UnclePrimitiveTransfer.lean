/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Bilinear
public import QICLean.Kraus.Injectivity
public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
public import QICLean.Channel.Peripheral.Spectrum.Spectrum
public import TNLean.MPS.Tensor
import QICLean.Analysis.Norm.UnitNormalizationDistance
import QICLean.Channel.Peripheral.Spectrum.AdjointSpectrum
import QICLean.Kraus.Wielandt.Primitivity.EasyDirections
import QICLean.Kraus.Wielandt.Primitivity.VectorSpreadToPrimitive
import QICLean.Channel.Irreducible.CollatzWielandt
import QICLean.Channel.KrausMap.KrausMap
import QICLean.Channel.Schwarz.RussoDye
import QICLean.Kraus.Transfer
import QICLean.Spectral.Radius.PowerDecay
import TNLean.Algebra.PowerConvergence

/-!
# Exponential transfer convergence for the normalized uncle blocks

An injective unital block has primitive transfer dynamics. The
stationary trace functional defines its canonical rank-one projection;
subtracting that projection leaves spectral radius strictly below one.
Gelfand's formula then gives quantitative convergence of the
transfer powers. No convergence or spectral-gap hypothesis is added:
\(\|\mathcal E_A^n(X)-\operatorname{tr}(\rho X)\,I\|\le Cr^n\|X\|\) with
\(0<r<1\).

Source: arXiv:1210.6613, Lemma exptransferoperator, lines 1165–1175,
under the normalized standard form used in the gaplessness argument.
-/

@[expose] public section

open scoped Matrix BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator Topology

namespace MPSTensor

variable {α : Type*} [Fintype α] [DecidableEq α] {D : ℕ}

/-- The functional \(X \mapsto \operatorname{tr}(\rho X)\) of a stationary density.
Source: arXiv:1210.6613, the rank-one limit in Lemma exptransferoperator,
lines 1165–1175. -/
noncomputable def uncleDensityFunctional (ρ : Matrix (Fin D) (Fin D) ℂ) :
    Matrix (Fin D) (Fin D) ℂ →ₗ[ℂ] ℂ :=
  (Matrix.traceLinearMap (Fin D) ℂ ℂ).comp (mulLeftLinearMap (n := Fin D) ℂ ρ)

/-- The rank-one contraction \(X \mapsto \operatorname{tr}(\rho X)\,I\) onto the
identity. Source: arXiv:1210.6613, Lemma exptransferoperator, lines 1165–1175. -/
noncomputable def uncleDensityProjection (ρ : Matrix (Fin D) (Fin D) ℂ) :
    Matrix (Fin D) (Fin D) ℂ →ₗ[ℂ] Matrix (Fin D) (Fin D) ℂ :=
  (uncleDensityFunctional ρ).smulRight 1

private theorem uncleDensityFunctional_one (ρ : Matrix (Fin D) (Fin D) ℂ)
    (htr : Matrix.trace ρ = 1) : uncleDensityFunctional ρ 1 = 1 := by
  simp [uncleDensityFunctional, htr]

omit [DecidableEq α] in
private theorem uncleDensityFunctional_map (A : MPTensor α (Fin D))
    (ρ : Matrix (Fin D) (Fin D) ℂ) (hfix : Kraus.adjointMap A ρ = ρ)
    (X : Matrix (Fin D) (Fin D) ℂ) :
    uncleDensityFunctional ρ (Kraus.mapLM A X) = uncleDensityFunctional ρ X := by
  change Matrix.trace (ρ * Kraus.mapLM A X) = Matrix.trace (ρ * X)
  rw [Kraus.mapLM_apply, Kraus.trace_mul_map_eq_trace_adjointMap_mul, hfix]

omit [DecidableEq α] in
/-- Source block injectivity and unital normalization imply
peripheral primitivity; arXiv:1210.6613, Lemma exptransferoperator.
The trace-preserving bridge is applied to the adjoint family and then
transported back algebraically, with no adjoint norm comparison. -/
theorem uncleTransfer_isPrimitive_of_injective_unital [NeZero D]
    (A : MPTensor α (Fin D)) (hA : Kraus.IsInjective A) (hU : Kraus.mapLM A 1 = 1) :
    _root_.IsPrimitive (Kraus.mapLM A) := by
  classical
  have hspan : Kraus.wordSpan (fun i ↦ (A i)ᴴ) 1 = ⊤ :=
    (Kraus.isNBlkInjective_conjTranspose_iff A 1).mpr
      ((Kraus.isInjective_iff_isNBlkInjective_one A).mp hA)
  have hTP : Kraus.IsTP (fun i ↦ (A i)ᴴ) := by
    simpa only [Kraus.IsTP, Matrix.conjTranspose_conjTranspose,
      Kraus.mapLM_apply, Kraus.map_apply, Matrix.mul_one] using hU
  have hPrim := Kraus.isPrimitive_mapLM_of_isTP_of_vectorSpreadSpan_eq_top
    (fun i ↦ (A i)ᴴ) hTP
    (fun φ hφ ↦ Kraus.vectorSpreadSpan_eq_top_of_wordSpan_eq_top _ hspan φ hφ)
  have hspec := Kraus.peripheralEigenvalues_mapLM_conjTranspose (fun i ↦ (A i)ᴴ)
  simp only [Matrix.conjTranspose_conjTranspose] at hspec
  rw [isPrimitive_iff] at hPrim ⊢
  rw [hspec, hPrim]
  simp

omit [DecidableEq α] in
/-- Subtracting the canonical rank-one contraction from a source
injective unital transfer leaves spectral radius strictly below one.
Source: arXiv:1210.6613, Lemma exptransferoperator, lines 1165–1175. -/
theorem uncleTransfer_complement_spectralRadius_lt_one
    (A : MPTensor α (Fin D)) (hA : Kraus.IsInjective A) (hU : Kraus.mapLM A 1 = 1)
    (ρ : Matrix (Fin D) (Fin D) ℂ) (htr : Matrix.trace ρ = 1)
    (hfix : Kraus.adjointMap A ρ = ρ) :
    spectralRadius ℂ ((Module.End.toContinuousLinearMap (Matrix (Fin D) (Fin D) ℂ))
      (Kraus.mapLM A - uncleDensityProjection ρ)) < 1 := by
  classical
  have : NeZero D := Matrix.neZero_of_trace_eq_one htr
  let E := Kraus.mapLM A
  let f := uncleDensityFunctional ρ
  let P := uncleDensityProjection ρ
  have hf1 : f 1 = 1 := uncleDensityFunctional_one ρ htr
  have hfE (X) : f (E X) = f X := uncleDensityFunctional_map A ρ hfix X
  have hfP (X) : f (P X) = f X := by
    simp [P, uncleDensityProjection, f, hf1]
  have hPos : IsPositiveMap E := Kraus.isPositiveMap_mapLM A
  have hIrr : IsIrreducibleMap E := Kraus.injective_implies_irreducibleCP A hA
  have hPrim := uncleTransfer_isPrimitive_of_injective_unital A hA hU
  change spectralRadius ℂ ((Module.End.toContinuousLinearMap
    (Matrix (Fin D) (Fin D) ℂ)) (E - P)) < 1
  apply spectralRadius_lt_one_of_eigenvalues_lt_one
  intro ν hν
  obtain ⟨X, hX⟩ := hν.exists_hasEigenvector
  have hNX : (E - P) X = ν • X := Module.End.mem_eigenspace_iff.mp hX.1
  by_cases hfX : f X = 0
  · have hPX : P X = 0 := by simp [P, uncleDensityProjection, f, hfX]
    have hEX : E X = ν • X := by
      simpa only [LinearMap.sub_apply, hPX, sub_zero] using hNX
    have hEig : Module.End.HasEigenvalue E ν :=
      hasEigenvalue_of_eigenvector_eq E ν X hEX hX.2
    have hle : ‖ν‖ ≤ 1 := hPos.eigenvalue_norm_le_one_of_map_one_eq_one hU ν hEig
    by_contra hn
    have hnorm : ‖ν‖ = 1 := le_antisymm hle (le_of_not_gt hn)
    have hν1 : ν = 1 := hPrim.unique_peripheral ν hEig hnorm
    rw [hν1, one_smul] at hEX
    obtain ⟨c, hc⟩ := eigenvector_eq_smul_of_irreducible_positive E hPos hIrr zero_le_one
      (Matrix.PosDef.one (n := Fin D) (R := ℂ))
      (by simpa only [Complex.ofReal_one, one_smul] using hU)
      (by simpa only [Complex.ofReal_one, one_smul] using hEX)
    have hc0 : c = 0 := by simpa [hc, hf1] using hfX
    exact hX.2 (by rw [hc, hc0, zero_smul])
  · have heq := congrArg f hNX
    change f (E X - P X) = f (ν • X) at heq
    simp only [map_sub, map_smul, hfE, hfP, sub_self, smul_eq_mul] at heq
    have hν0 : ν = 0 := (mul_eq_zero.mp heq.symm).resolve_right hfX
    simp [hν0]

omit [DecidableEq α] in
/-- Source transfer powers converge geometrically to their
canonical weighted trace contraction. The strict complementary gap and
peripheral primitivity are derived from block injectivity and unitality,
not assumed. Source: arXiv:1210.6613, Lemma exptransferoperator. -/
theorem uncleTransfer_pow_sub_projection_bound
    (A : MPTensor α (Fin D)) (hA : Kraus.IsInjective A) (hU : Kraus.mapLM A 1 = 1)
    (ρ : Matrix (Fin D) (Fin D) ℂ) (htr : Matrix.trace ρ = 1)
    (hfix : Kraus.adjointMap A ρ = ρ) :
    ∃ C r : ℝ, 0 < C ∧ 0 < r ∧ r < 1 ∧
      ∀ n : ℕ, 0 < n → ∀ X : Matrix (Fin D) (Fin D) ℂ,
        ‖((Kraus.mapLM A) ^ n) X - Matrix.trace (ρ * X) • 1‖ ≤ C * r ^ n * ‖X‖ := by
  let P := uncleDensityProjection ρ
  have hEP : Kraus.mapLM A * P = P := LinearMap.ext fun X ↦ by simp [P, uncleDensityProjection, hU]
  have hPE : P * Kraus.mapLM A = P := LinearMap.ext fun X ↦
    congrArg (· • (1 : Matrix (Fin D) (Fin D) ℂ)) (uncleDensityFunctional_map A ρ hfix X)
  have hPP : P * P = P := LinearMap.ext fun X ↦ by
    simp [P, uncleDensityProjection, uncleDensityFunctional_one ρ htr]
  obtain ⟨C, r, hC, hr, hr1, hbound⟩ := exists_norm_pow_sub_le_of_spectralRadius_lt_one hEP hPE hPP
    (uncleTransfer_complement_spectralRadius_lt_one A hA hU ρ htr hfix)
  exact ⟨C, r, hC, hr, hr1, fun n _ X ↦ ContinuousLinearMap.le_of_opNorm_le _ (hbound n) X⟩

end MPSTensor
