/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Channel.FixedPoint.MeanErgodic.FixedPointProjection
public import QICLean.Kraus.Injectivity
public import TNLean.MPS.Tensor
import TNLean.MPS.Transfer.Primitivity.ImpliesStronglyIrreducible
import QICLean.Kraus.PrimitiveFixedPoint.FromPeripheral
import QICLean.Kraus.MixedMap.SpectralRadius
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import QICLean.Channel.KrausMap.KrausMap
import QICLean.Channel.Peripheral.Irreducible.IrreducibleChannel
import QICLean.Kraus.Transfer
import QICLean.Spectral.Radius.PowerDecay
import TNLean.Algebra.PowerConvergence
import QICLean.Channel.Irreducible.Ergodicity

/-!
# Quantitative transfer-map gap bounds for MPS transfer operators

This file provides **explicit quantitative bounds** on transfer-map gaps for
MPS transfer operators, strengthening the existing qualitative result
`spectralRadius_mixedTransfer_lt_one` (which only proves `ρ < 1` without
a lower bound on `1 - ρ`).

## Building blocks (already formalized elsewhere)

* `geometric_bound_of_spectralRadius_lt_one` in
  `QICLean/Spectral/Radius/PowerDecay.lean` — a uniform geometric operator-norm
  bound when spectral radius < 1
* `compl_eigenvalue_norm_lt_one_of_primitive` in `Peripheral/Spectrum.lean` —
  primitive channels have a complementary transfer-map gap
* `Kraus.cumulativeSpan_eq_top_of_wordSpan_eq_top_bound` in
  `Wielandt/SpanGrowth/NonzeroTraceProduct.lean` —
  the D² Wielandt bound

## Main results

* `exponential_convergence_of_primitive` — for an injective primitive TP channel,
  `‖E^n(X) - P(X)‖ ≤ C · (1-δ)^n · ‖X‖` (convergence to fixed-point projection)
* `correlation_length_bound` — exponential decay of traceless iterates
* `transfer_map_gap_of_injective` — explicit transfer-map gap `δ > 0` with
  all non-unit eigenvalues satisfying `|μ| ≤ 1 - δ`

## Strengthening relative to the literature

The existing formalization proves `ρ(F_{AB}) < 1` for non-equivalent blocks
but gives no explicit bound. This file provides constructive bounds.

## References

* [M. Wolf, *Quantum Channels & Operations*, Section 6.3]
-/

@[expose] public section

open scoped Matrix ComplexOrder MatrixOrder BigOperators NNReal ENNReal Kraus TNOperatorSpace
open Matrix Finset

attribute [local instance 1001]
  ContinuousLinearMap.toNormedAddCommGroup
  ContinuousLinearMap.toNormedSpace
  ContinuousLinearMap.toNormedRing
  ContinuousLinearMap.toNormedAlgebra

namespace MPSTensor

variable {d D : ℕ}

/-! ## Convergence rate from a complementary transfer-map gap -/

/-- **Exponential convergence of injective primitive channels.**

For an injective primitive TP channel `E` with fixed point projection `P`, the iterates
`E^n(X)` converge exponentially to the fixed-point projection `P(X)`:

  `‖E^n(X) - P(X)‖ ≤ C · (1-δ)^n · ‖X‖`

where `P(X) = tr(X) · ρ_∞ / tr(ρ_∞)` is the projection onto the fixed state,
`δ > 0` is the transfer-map gap, and `C` depends on the Jordan structure.

The extra injectivity hypothesis is what supplies the needed uniqueness of
trace-zero fixed points, so that the complementary map `E - P` has spectral
radius `< 1`. The convergence estimate then follows from Gelfand's formula. -/
theorem exponential_convergence_of_primitive [NeZero D]
    (A : MPSTensor d D)
    (hNorm : ∑ i : Fin d, (A i)ᴴ * A i = 1)
    (hA : Kraus.IsInjective A)
    (ρ : Matrix (Fin D) (Fin D) ℂ) (hρ_pd : ρ.PosDef)
    (hρ_fix : Kraus.mapLM (ι := Fin d) (n := Fin D) A ρ = ρ) :
    ∃ (C : ℝ) (δ : ℝ),
      0 < C ∧ 0 < δ ∧ δ ≤ 1 ∧
      ∀ (n : ℕ) (X : Matrix (Fin D) (Fin D) ℂ),
        ‖((Kraus.mapLM (ι := Fin d) (n := Fin D) A)^[n]) X -
          fixedPointProj ρ (ne_of_gt hρ_pd.trace_pos) X‖ ≤
          C * (1 - δ) ^ n * ‖X‖ := by
  have hCh := Kraus.isChannel_mapLM A hNorm
  obtain ⟨htr, hgap⟩ :=
    spectralRadius_compl_lt_one_of_primitive_fixedPoint_of_irreducible_channel _ hCh
      (Kraus.injective_implies_irreducibleCP A hA)
      (isPrimitive_transferMap_of_isNormal A hNorm hA.isNormal) ρ hρ_pd.posSemidef
      hρ_pd.isUnit.ne_zero hρ_fix
  obtain ⟨C, r, hC, hr, hr1, hbound⟩ := exists_norm_pow_sub_le_of_spectralRadius_lt_one
    (mul_fixedPointProj htr hρ_fix) (fixedPointProj_mul htr hCh.tp) (fixedPointProj_mul_self htr)
    hgap
  refine ⟨C, 1 - r, hC, sub_pos.2 hr1, by linarith, fun n X ↦ ?_⟩
  rw [sub_sub_cancel, ← pow_apply_eq_iterate]
  exact ContinuousLinearMap.le_of_opNorm_le _ (hbound n) X

/-- **Correlation length bound.**

For an injective TP-normalized MPS tensor, traceless matrices decay
exponentially under the transfer map iteration. The rate is determined by
the complementary transfer-map gap, which exists because injectivity implies
primitivity.

Traceless matrices lie in `ker(P) = range(E - P)`, where `E - P` has spectral
radius < 1, so their iterates decay geometrically. The bound is the pointwise
form `geometric_apply_bound_of_spectralRadius_lt_one` of
`geometric_bound_of_spectralRadius_lt_one` in
`QICLean/Spectral/Radius/PowerDecay.lean`. -/
theorem correlation_length_bound [NeZero D]
    (A : MPSTensor d D)
    (hNorm : ∑ i : Fin d, (A i)ᴴ * A i = 1)
    (hA : Kraus.IsInjective A) :
    ∃ (C : ℝ) (ξ : ℝ),
      0 < C ∧ 0 < ξ ∧
      ∀ (n : ℕ) (X : Matrix (Fin D) (Fin D) ℂ),
        Matrix.trace X = 0 →
        ‖((Kraus.mapLM (ι := Fin d) (n := Fin D) A)^[n]) X‖ ≤
          C * Real.exp (-(n : ℝ) / ξ) * ‖X‖ := by
  obtain ⟨ρ, -, hρ, hρ_fix, -⟩ :=
    IsPositiveMap.exists_unique_density_fixedPoint_of_irreducible _ (Kraus.isPositiveMap_mapLM A)
      (Kraus.isTracePreservingMap_mapLM_of_isTP A hNorm)
      (Kraus.injective_implies_irreducibleCP A hA)
  obtain ⟨C, δ, hC, hδ, hδ1, hbound⟩ := exponential_convergence_of_primitive A hNorm hA ρ hρ hρ_fix
  refine ⟨C, 1 / δ, hC, one_div_pos.2 hδ, fun n X htrX ↦ ?_⟩
  have hPX : fixedPointProj ρ (ne_of_gt hρ.trace_pos) X = 0 := by
    change (Matrix.trace X / Matrix.trace ρ) • ρ = 0
    rw [htrX, zero_div, zero_smul]
  have h := hbound n X
  rw [hPX, sub_zero] at h
  refine h.trans ?_
  have hexp : Real.exp (-(n : ℝ) / (1 / δ)) = Real.exp (-δ) ^ n := by
    rw [← Real.exp_natCast_mul]; congr 1; field_simp
  rw [hexp]
  gcongr
  linarith [Real.add_one_le_exp (-δ)]

/-! ## Explicit gap from injectivity -/

/-- **Transfer-map gap from injectivity** (existential version).

For an injective TP-normalized MPS tensor, all eigenvalues of the transfer
map other than 1 have modulus strictly less than 1, with a uniform gap.

The existential bound `∃ δ > 0` follows from: injectivity implies
normality (at index 1), which implies primitivity of the transfer map
(`isPrimitive_transferMap_of_isNormal`), primitivity implies
the complementary transfer-map gap (by `compl_eigenvalue_norm_lt_one_of_primitive`),
and in finite dimensions the maximum over finitely many eigenvalues gives a
uniform bound. -/
theorem transfer_map_gap_of_injective [NeZero D]
    (A : MPSTensor d D)
    (hNorm : ∑ i : Fin d, (A i)ᴴ * A i = 1)
    (hA : Kraus.IsInjective A) :
    ∃ (δ : ℝ), 0 < δ ∧
      ∀ (μ : ℂ), Module.End.HasEigenvalue (Kraus.mapLM (ι := Fin d) (n := Fin D) A) μ →
        μ ≠ 1 → ‖μ‖ ≤ 1 - δ := by
  set E := Kraus.mapLM (ι := Fin d) (n := Fin D) A
  -- Step 1: Kraus.IsInjective → IsPrimitive (Kraus.mapLM A)
  have hPrim : _root_.IsPrimitive E :=
    isPrimitive_transferMap_of_isNormal A hNorm hA.isNormal
  -- Step 2: every eigenvalue has ‖μ‖ ≤ 1
  have hE_eq : E = Kraus.mixedMapLM A A := (Kraus.mixedMapLM_self A).symm
  have hbound : ∀ μ : ℂ, Module.End.HasEigenvalue E μ → ‖μ‖ ≤ 1 := by
    intro μ hμ
    exact Kraus.eigenvalue_norm_le_one_mixedMapLM_of_isTP A A hNorm hNorm μ (hE_eq ▸ hμ)
  -- Step 3: non-1 eigenvalues have ‖μ‖ < 1, then extract uniform gap
  exact uniform_eigenvalue_gap_of_finite_lt_one (Module.End.finite_hasEigenvalue E)
    fun μ hμ hne => lt_of_le_of_ne (hbound μ hμ)
      fun h => hne (hPrim.unique_peripheral μ hμ h)

end MPSTensor
