/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Kraus.MixedMap.SpectralRadius
public import QICLean.Kraus.PrimitiveFixedPoint
public import TNLean.MPS.ParentHamiltonian.BoundaryMap.GroundSpaceGram
import TNLean.MPS.ParentHamiltonian.BoundaryMap.MixedBoundaryGram
import TNLean.MPS.ParentHamiltonian.BoundaryMap.GramInverseConvergence
import TNLean.MPS.Transfer.Spectrum.TransferOperatorGapNT
import QICLean.Kraus.BlockingTransfer

/-!
# Decay of overlaps between block ground spaces

Mixed-transfer decay and the invertibility of the limiting boundary Gram
operators give a uniform bound on inner products of ground-space vectors.
This follows Nachtergaele, arXiv:cond-mat/9410110, proof of Lemma `disjoint`,
equations `C1C2` and `limP12`.
-/

@[expose] public section

open MPTensor

open scoped Matrix InnerProductSpace ComplexOrder

namespace MPSTensor

variable {α : Type*} [Fintype α] [DecidableEq α] {D₁ D₂ : ℕ}

omit [DecidableEq α] in
/-- The ground space of a left-canonical tensor is not contained in a ground space to which it is
nearly orthogonal: a vector in both would be zero, while \(\sum_w (A^w)^\dagger A^w = 1\). -/
theorem not_groundSpace_le_of_forall_norm_inner_le {N : ℕ}
    [NeZero D₁] {A : MPTensor α (Fin D₁)} {B : MPTensor α (Fin D₂)}
    (hA : ∑ i, (A i)ᴴ * A i = 1) {ε : ℝ} (hε : ε < 1)
    (h : ∀ x ∈ (groundSpace A N).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap,
      ∀ y ∈ (groundSpace B N).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap,
        ‖⟪x, y⟫_ℂ‖ ≤ ε * ‖x‖ * ‖y‖) :
    ¬ groundSpace A N ≤ groundSpace B N := fun hle ↦ by
  have hzero (ψ) (hψ : ψ ∈ groundSpace A N) : ψ = 0 := by
    have h := h (WithLp.toLp 2 ψ) ⟨ψ, hψ, rfl⟩ (WithLp.toLp 2 ψ) ⟨ψ, hle hψ, rfl⟩
    rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm] at h
    have : ‖WithLp.toLp 2 ψ‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖WithLp.toLp 2 ψ‖]
    simpa using this
  have hword (σ : Fin N → α) : Kraus.evalWord A (List.ofFn σ) = 0 :=
    Matrix.ext_iff_trace_mul_right.mpr fun Y ↦ by
      simpa [groundSpaceMap_apply] using congrFun (hzero _ ⟨Y, rfl⟩) σ
  simpa [hword] using Kraus.sum_evalWord_conjTranspose_mul_evalWord A hA N

omit [DecidableEq α] in
/-- A strict mixed-transfer spectral-radius bound gives operator-norm decay
of the mixed boundary Gram operator, as in Nachtergaele,
arXiv:cond-mat/9410110, proof of Lemma `disjoint`, equation `limP12`. -/
theorem adjoint_groundSpaceMapES_comp_tendsto_zero_of_spectralRadius_lt_one
    (A : MPTensor α (Fin D₁)) (B : MPTensor α (Fin D₂))
    (hgap : Kraus.mixedMapSpectralRadius B A < 1) :
    Filter.Tendsto (fun n ↦ (groundSpaceMapES A n).adjoint.comp (groundSpaceMapES B n))
      Filter.atTop (nhds 0) := by
  classical
  exact adjoint_groundSpaceMapES_comp_tendsto_zero A B
      (Kraus.mixedMapLM_pow_tendsto_zero_of_spectralRadius_lt_one B A hgap)

end MPSTensor

namespace Kraus.HasComplementaryFixedPointGap

open MPSTensor

variable {α : Type*} [Fintype α] [DecidableEq α] {D₁ D₂ : ℕ}
variable [NeZero D₁] [NeZero D₂]

omit [DecidableEq α] in
/-- The mixed boundary Gram operator of two inequivalent normalized primitive tensors tends to
zero: their mixed transfer map has spectral radius less than one. This is Nachtergaele,
arXiv:cond-mat/9410110, proof of Lemma `disjoint`, equation `limP12`. Inequivalence is imposed
only when the bond dimensions agree. -/
theorem adjoint_groundSpaceMapES_comp_tendsto_zero_of_inequivalent
    {A : MPTensor α (Fin D₁)} {B : MPTensor α (Fin D₂)}
    {ρ : Matrix (Fin D₁) (Fin D₁) ℂ} {σ : Matrix (Fin D₂) (Fin D₂) ℂ}
    (hA : Kraus.HasComplementaryFixedPointGap A ρ) (hB : Kraus.HasComplementaryFixedPointGap B σ)
    (hρ : ρ.PosDef) (hσ : σ.PosDef)
    (hDistinct : ∀ h : D₂ = D₁, ¬ MPTensor.GaugePhaseEquiv (h ▸ B) A) :
    Filter.Tendsto (fun n ↦ (groundSpaceMapES A n).adjoint.comp (groundSpaceMapES B n))
      Filter.atTop (nhds 0) := by
  classical
  exact adjoint_groundSpaceMapES_comp_tendsto_zero_of_spectralRadius_lt_one A B
    (mixedMapSpectralRadius_lt_one_of_inequivalent_of_irreducible_TP B A
      (hB.isIrreducibleFamily_of_posDef hσ) (hA.isIrreducibleFamily_of_posDef hρ)
      hB.norm hA.norm hDistinct)

omit [DecidableEq α] in
/-- Distinct normalized primitive blocks have asymptotically orthogonal local
ground spaces. This is Nachtergaele, arXiv:cond-mat/9410110, equation
`limitepsilonm` (lines 1661--1675), in the trace-preserving tensor convention;
the proof combines the boundary normalization and mixed-transfer estimates of
Lemma `disjoint`, equations `C1C2` and `limP12`.
Inequivalence is imposed only when the bond dimensions agree. -/
theorem eventually_norm_inner_map_groundSpace_le_of_inequivalent
    {A : MPTensor α (Fin D₁)} {B : MPTensor α (Fin D₂)}
    {ρ : Matrix (Fin D₁) (Fin D₁) ℂ} {σ : Matrix (Fin D₂) (Fin D₂) ℂ}
    (hA : Kraus.HasComplementaryFixedPointGap A ρ) (hB : Kraus.HasComplementaryFixedPointGap B σ)
    (hρ : ρ.PosDef) (hσ : σ.PosDef)
    (hDistinct : ∀ h : D₂ = D₁, ¬ MPTensor.GaugePhaseEquiv (h ▸ B) A)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in Filter.atTop, ∀ x ∈ ((groundSpace A n).map (WithLp.linearEquiv 2 ℂ
        _).symm.toLinearMap), ∀ y ∈ ((groundSpace B n).map
            (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap),
      ‖⟪x, y⟫_ℂ‖ ≤ ε * ‖x‖ * ‖y‖ := by
  classical
  let c := fun n ↦ Real.sqrt ‖Ring.inverse (groundSpaceGram A n)‖ *
    ‖(groundSpaceMapES A n).adjoint.comp (groundSpaceMapES B n)‖ *
    Real.sqrt ‖Ring.inverse (groundSpaceGram B n)‖
  have hc : Filter.Tendsto c Filter.atTop (nhds 0) := by
    have hleft := (Real.continuous_sqrt.tendsto _).comp
      (hA.groundSpaceGram_ringInverse_tendsto hρ).norm
    have hright := (Real.continuous_sqrt.tendsto _).comp
      (hB.groundSpaceGram_ringInverse_tendsto hσ).norm
    have hmiddle :=
      (hA.adjoint_groundSpaceMapES_comp_tendsto_zero_of_inequivalent hB hρ hσ hDistinct).norm
    simpa only [c, Function.comp_def, norm_zero, mul_zero, zero_mul] using
      (hleft.mul hmiddle).mul hright
  filter_upwards [(tendsto_order.1 hc).2 ε hε,
    hA.eventually_groundSpaceGram_isUnit_and_inverse_bound hρ
      (a := 1 / 2) (by norm_num) (by norm_num),
    hB.eventually_groundSpaceGram_isUnit_and_inverse_bound hσ
      (a := 1 / 2) (by norm_num) (by norm_num)] with n hn hnA hnB x hx y hy
  have h := norm_inner_map_groundSpace_le_mixedGram A B n
    (groundSpaceMapES_injective_of_isUnit_groundSpaceGram hnA.1)
    (groundSpaceMapES_injective_of_isUnit_groundSpaceGram hnB.1) hx hy
  simp only [ContinuousLinearMap.inverseGram_eq_ringInverse] at h
  change ‖⟪x, y⟫_ℂ‖ ≤ c n * ‖x‖ * ‖y‖ at h
  exact h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hn.le (norm_nonneg x)) (norm_nonneg y))

end Kraus.HasComplementaryFixedPointGap
