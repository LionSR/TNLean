/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Analysis.Projection.PositiveContractionDetectability
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order

/-!
# One positive filter step

A gate checks an effect `0 ≤ A ≤ 1` by retaining the component
`√(1-A)`. Its displacement relative to an arbitrary reference
is paid for by the energy of the reference, with coefficient one.
-/

@[expose] public section

open scoped InnerProductSpace

namespace TNLean.PEPS.TorusSweep

open ContinuousLinearMap

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {a : ι → E →L[ℂ] E} {l s : List ι} {x y : E} {d t : ℕ}

/-- A family of positive contractions. -/
structure Effects (a : ι → E →L[ℂ] E) : Prop where
  nonneg : ∀ i, 0 ≤ a i
  le_one : ∀ i, a i ≤ 1

/-- The retained branch of a binary test. -/
noncomputable def gate (A : E →L[ℂ] E) := CFC.sqrt (1 - A)

variable {A : E →L[ℂ] E}

theorem gate_nonneg (A : E →L[ℂ] E) : 0 ≤ gate A := CFC.sqrt_nonneg _

theorem gate_le_one (h₀ : 0 ≤ A) : gate A ≤ 1 :=
  (CFC.sqrt_le_sqrt _ _ (sub_le_self 1 h₀)).trans_eq CFC.sqrt_one

theorem gate_norm (h₀ : 0 ≤ A) (h₁ : A ≤ 1) : ‖gate A‖ ≤ 1 := by
  refine opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul]
  exact norm_cfcSqrt_apply_le (sub_nonneg.mpr h₁) (sub_le_self 1 h₀) x

theorem gate_sq (h₁ : A ≤ 1) : gate A * gate A = 1 - A :=
  CFC.sqrt_mul_sqrt_self _ (sub_nonneg.mpr h₁)

theorem energy_nonneg (h₀ : 0 ≤ A) (x : E) : 0 ≤ RCLike.re ⟪x, A x⟫_ℂ := by
  rw [re_inner_apply_eq_norm_sq_cfcSqrt h₀]
  exact sq_nonneg _

theorem square_le_energy (h₀ : 0 ≤ A) (h₁ : A ≤ 1) (x : E) :
    ‖A x‖ ^ 2 ≤ RCLike.re ⟪x, A x⟫_ℂ := by
  rw [re_inner_apply_eq_norm_sq_cfcSqrt h₀]
  have h := norm_cfcSqrt_apply_le h₀ h₁ (CFC.sqrt A x)
  rw [← mul_apply_eq_comp, CFC.sqrt_mul_sqrt_self _ h₀] at h
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

theorem gate_loss (h₀ : 0 ≤ A) (h₁ : A ≤ 1) (x : E) :
    ‖gate A x‖ ^ 2 = ‖x‖ ^ 2 - RCLike.re ⟪x, A x⟫_ℂ := by
  rw [gate, norm_sq_cfcSqrt_one_sub h₀ h₁, re_inner_apply_eq_norm_sq_cfcSqrt h₀]

/-- A single comparison with a reference vector. In a product the
middle distances telescope, even when successive gates do not commute. -/
theorem gate_step (h₀ : 0 ≤ A) (h₁ : A ≤ 1) (x y : E) :
    ‖x - gate A y‖ ^ 2 ≤ ‖x - y‖ ^ 2 + RCLike.re ⟪x, A x⟫_ℂ := by
  have hs : ⟪gate A y, x⟫_ℂ = ⟪y, gate A x⟫_ℂ :=
    (gate_nonneg A).isSelfAdjoint.isSymmetric y x
  have h := energy_nonneg (sub_nonneg.mpr (gate_le_one h₀)) (x - y)
  rw [sub_apply, one_apply_eq_self, inner_sub_right, map_sub, inner_self_eq_norm_sq,
    map_sub (gate A), inner_sub_left, inner_sub_right, inner_sub_right,
    ← hs] at h
  have hx := square_le_energy (gate_nonneg A) (gate_le_one h₀) x
  have hy := square_le_energy (gate_nonneg A) (gate_le_one h₀) y
  rw [gate_loss h₀ h₁] at hx
  simp only [map_sub, inner_re_symm (gate A y) x] at h
  rw [norm_sub_sq (𝕜 := ℂ), norm_sub_sq (𝕜 := ℂ) x y]
  rw [norm_sub_sq (𝕜 := ℂ) x y] at h
  linarith

end TNLean.PEPS.TorusSweep
