/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusSweep.Comparison

/-!
# Operator lower bounds for the two comparisons

Write the energy shift as a scalar multiple of the identity.
Off the forward sector one also has the positive gap term.
-/

@[expose] public section

open Matrix ManyBody
open scoped InnerProductSpace Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace TNLean.PEPS.TorusSweep

variable {V ι : Type*} [Fintype V] [DecidableEq V]
  {X : V → Type*} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
  {A : ι → Matrix (Config X) (Config X) ℂ} {J U : Finset V}
  {x y z u : EuclideanSpace ℂ (Config X)}
  {P O M : Matrix (Config X) (Config X) ℂ} {l : List ι}
  {S T : Finset ι} {d t : ℕ} {η ε δ γ β r μ : ℝ}

open TorusCover ManyBody.GlobalMarkov

variable [Fintype ι]

omit [Fintype ι] in
theorem budget_amplitude (A : ι → Matrix (Config X) (Config X) ℂ)
    (S : Finset ι) (x : EuclideanSpace ℂ (Config X)) :
    budget (actions A) S x = (amplitude x x (∑ i ∈ S, A i)).re := by
  unfold budget actions
  rw [← map_sum]
  rfl

omit [Fintype ι] in
theorem amplitude_mono (x : EuclideanSpace ℂ (Config X)) (h : O ≤ M) :
    (amplitude x x O).re ≤ (amplitude x x M).re := by
  have he := toEuclideanCLM_le_toEuclideanCLM_iff.mpr (sub_nonneg.mpr h)
  rw [map_zero] at he
  have ht : 0 ≤ (amplitude x x (M - O)).re := energy_nonneg he x
  rwa [map_sub, Complex.sub_re, sub_nonneg] at ht

omit [Fintype ι] in
theorem amplitude_weight (x : EuclideanSpace ℂ (Config X)) (α : ℝ) :
    (amplitude x x ((α : ℂ) • 1)).re = α * ‖x‖ ^ 2 := by
  rw [map_smul, smul_eq_mul, amplitude_one, Complex.re_ofReal_mul]
  exact congrArg (α * ·) (inner_self_eq_norm_sq (𝕜 := ℂ) x)

omit [Fintype ι] in
theorem amplitude_excited (hp : IsStarProjection P) (x : EuclideanSpace ℂ (Config X))
    (γ : ℝ) : (amplitude x x ((γ : ℂ) • (1 - P))).re =
      γ * ‖x - toEuclideanCLM (𝕜 := ℂ) P x‖ ^ 2 := by
  have he : (1 - P)ᴴ = 1 - P := hp.one_sub.isSelfAdjoint.star_eq
  have ht : amplitude x x (1 - P) = ⟪toEuclideanLin (1 - P) x,
      toEuclideanLin (1 - P) x⟫_ℂ := by
    rw [← LinearMap.adjoint_inner_right, ← toEuclideanLin_conjTranspose_eq_adjoint, he,
      ← toEuclideanLin_mul_apply, hp.one_sub.isIdempotentElem.eq, amplitude_apply]
  rw [map_smul, smul_eq_mul, Complex.re_ofReal_mul, ht, map_sub, LinearMap.sub_apply,
    toEuclideanLin_one_apply]
  exact congrArg (γ * ·) (inner_self_eq_norm_sq (𝕜 := ℂ) (x - toEuclideanLin P x))

theorem lower_bound (hl : (μ : ℂ) • 1 ≤ ∑ i, A i) (v : EuclideanSpace ℂ (Config X)) :
    μ * ‖v‖ ^ 2 ≤ budget (actions A) Finset.univ v := by
  rw [budget_amplitude, ← amplitude_weight v μ]
  exact amplitude_mono v hl

theorem sector_bound (hp : IsStarProjection P)
    (hl : (γ : ℂ) • (1 - P) ≤ (∑ i, A i) + (β : ℂ) • 1)
    (v : EuclideanSpace ℂ (Config X)) :
    γ * ‖v - toEuclideanCLM (𝕜 := ℂ) P v‖ ^ 2 ≤
      budget (actions A) Finset.univ v + β * ‖v‖ ^ 2 := by
  have he := amplitude_mono v hl
  rw [amplitude_excited hp, map_add, Complex.add_re, amplitude_weight] at he
  rwa [budget_amplitude]

end TNLean.PEPS.TorusSweep
