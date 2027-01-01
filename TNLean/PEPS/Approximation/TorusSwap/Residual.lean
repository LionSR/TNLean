/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusSwap.Energy

/-!
# Visible leakage from a physical sector

The filter is positive, so its output overlaps the input at least
by its squared norm. Removing the ground component preserves this
inequality up to the disturbance of that component. A large residual
therefore gives a low-energy orthogonal vector which is still seen
by the original input.
-/

@[expose] public section

open scoped InnerProductSpace

namespace TNLean.PEPS.TorusSwap

open ContinuousLinearMap TorusSweep

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {a : ι → E →L[ℂ] E} {l s : List ι} {x y : E} {d t : ℕ}

variable {L : List (List ι)} {f : ι → ℕ} {g b : ℕ}

variable {S T : Finset ι} {η : ℝ}

variable {P F O R : E →L[ℂ] E} {u v z w : E} {δ ε ρ α β : ℝ}

theorem remove_norm (hp : IsStarProjection P) (x : E) : ‖x - P x‖ ≤ ‖x‖ :=
  IsStarProjection.norm_apply_le hp.one_sub x

theorem remove_zero (hp : IsStarProjection P) (x : E) : P (x - P x) = 0 := by
  rw [map_sub, IsStarProjection.apply_apply_self hp, sub_self]

/-- The lower bound is quadratic in the leakage, even though the
overlap with the reference vector may be small. -/
theorem residual_overlap (hp : IsStarProjection P) (h₀ : 0 ≤ F) (h₁ : F ≤ 1)
    (hv : ‖v‖ ≤ 1) (he : ‖P (F v) - F (P (F v))‖ ≤ δ) :
    ‖F v - P (F v)‖ ^ 2 - δ ≤ ‖⟪F v - P (F v), v⟫_ℂ‖ := by
  have h₁' := square_le_energy h₀ h₁ v
  have h₂ : RCLike.re ⟪v, P (F v) - F (P (F v))⟫_ℂ ≤ δ :=
    (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) hv).trans he))
  have hsym : ⟪F v, P (F v)⟫_ℂ = ⟪v, F (P (F v))⟫_ℂ :=
    h₀.isSelfAdjoint.isSymmetric v (P (F v))
  rw [inner_sub_right, map_sub, ← hsym,
    IsStarProjection.re_inner_apply_self hp] at h₂
  refine le_trans ?_ (Complex.re_le_norm _)
  change _ ≤ RCLike.re ⟪F v - P (F v), v⟫_ℂ
  rw [inner_re_symm, inner_sub_right, map_sub]
  linarith [IsStarProjection.norm_sq_eq hp (F v)]

variable [Fintype ι]

/-- A unit direction in the orthogonal sector with a controlled
total energy and a specified minimum overlap. -/
structure Residual (a : ι → E →L[ℂ] E) (P : E →L[ℂ] E) (v w : E)
    (ε α : ℝ) : Prop where
  norm : ‖w‖ = 1
  orthogonal : P w = 0
  energy : budget a Finset.univ w ≤ ε
  visible : α ≤ ‖⟪w, v⟫_ℂ‖

omit [CompleteSpace E] in
theorem normalize_residual (hr : 0 < ρ) (hw : ρ ≤ ‖w‖) (hw' : ‖w‖ ≤ 1)
    (hp : P w = 0) (he : budget a Finset.univ w ≤ ε) (hε : 0 ≤ ε)
    (hv : α ≤ ‖⟪w, v⟫_ℂ‖) :
    ∃ z, Residual a P v z (ε / ρ ^ 2) α := by
  have hpos := hr.trans_le hw
  let c := (‖w‖ : ℂ)⁻¹
  have hc : ‖c‖ = ‖w‖⁻¹ := by
    unfold c
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _)]
  refine ⟨c • w, ?_, by rw [map_smul, hp, smul_zero], ?_, ?_⟩
  · rw [norm_smul, hc, inv_mul_cancel₀ hpos.ne']
  · rw [budget_smul, hc, inv_pow, ← div_eq_inv_mul]
    gcongr
  rw [inner_smul_left, norm_mul, RCLike.norm_conj, hc]
  exact hv.trans (le_mul_of_one_le_left (norm_nonneg _)
    ((one_le_inv₀ hpos).mpr hw'))

end TNLean.PEPS.TorusSwap
