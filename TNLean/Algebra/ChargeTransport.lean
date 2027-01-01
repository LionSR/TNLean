/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Transporting invariant fields across a defect

Divide the action of each finite symmetry line by its positive vacuum
dimension. Each action is then contractive and a direct sum acts by a
convex combination. An invariant vector for such a combination is
invariant for each summand of positive weight. We give a quantitative
bound on the deviations and deduce an isometry of the invariant spaces
from two lists of finite decompositions in opposite directions.

See the circle defect sectors note for TNLean #11725.
-/

@[expose] public section

noncomputable section

namespace ChargeSpectrum

open scoped InnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] {I J : Type*}

/-- A contractive family can map a vector nearly to itself in the
weighted mean only when its weighted mean square displacement is
small. Zero weights are permitted. -/
theorem mean_defect_le [Fintype I] (x : E) (v : I → E) (w : I → ℝ)
    (hw : 0 ≤ w) (total : ∑ i, w i = 1) (bound : ∀ i, ‖v i‖ ≤ ‖x‖) :
    ∑ i, w i * ‖v i - x‖ ^ 2 ≤
      2 * ‖x - ∑ i, (w i : ℂ) • v i‖ * ‖x‖ := by
  let y := ∑ i, (w i : ℂ) • v i
  have cost (i : I) : ‖v i - x‖ ^ 2 ≤ 2 * (‖x‖ ^ 2 - (⟪v i, x⟫_ℂ).re) := by
    rw [norm_sub_sq (𝕜 := ℂ)]
    change ‖v i‖ ^ 2 - 2 * (⟪v i, x⟫_ℂ).re + ‖x‖ ^ 2 ≤ _
    nlinarith [sq_le_sq₀ (norm_nonneg (v i)) (norm_nonneg x) |>.mpr (bound i)]
  have val : (⟪y, x⟫_ℂ).re = ∑ i, w i * (⟪v i, x⟫_ℂ).re := by
    simp only [y, sum_inner, inner_smul_left]
    simp
  have est : (⟪x - y, x⟫_ℂ).re ≤ ‖x - y‖ * ‖x‖ :=
    (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _))
  rw [inner_sub_left, Complex.sub_re, val] at est
  have xx : (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 :=
    (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) x).symm
  rw [xx] at est
  calc
    _ ≤ ∑ i, 2 * (w i * ‖x‖ ^ 2 - w i * (⟪v i, x⟫_ℂ).re) := by
      apply Finset.sum_le_sum
      intro i _
      have h := mul_le_mul_of_nonneg_left (cost i) (hw i)
      linarith
    _ = 2 * (‖x‖ ^ 2 - ∑ i, w i * (⟪v i, x⟫_ℂ).re) := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul, total, one_mul]
    _ ≤ 2 * ‖x - y‖ * ‖x‖ := by linarith

/-- Fixing a normalized sum of lines forces invariance for every
positive-weight summand separately. -/
theorem fixed_of_mean [Fintype I] (x : E) (v : I → E) (w : I → ℝ)
    (hw : 0 ≤ w) (total : ∑ i, w i = 1) (bound : ∀ i, ‖v i‖ ≤ ‖x‖)
    (fixed : (∑ i, (w i : ℂ) • v i) = x) {j : I} (pos : 0 < w j) :
    v j = x := by
  have h := mean_defect_le x v w hw total bound
  rw [fixed, sub_self, norm_zero, mul_zero, zero_mul] at h
  have hn (i : I) (_ : i ∈ Finset.univ) : 0 ≤ w i * ‖v i - x‖ ^ 2 :=
    mul_nonneg (hw i) (sq_nonneg _)
  have step := (Finset.single_le_sum hn (Finset.mem_univ j)).trans h
  by_contra bad
  exact (mul_pos pos (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr bad)) 2)).not_ge step

/-- Fields fixed by all normalized symmetry actions. -/
def neutralFields (X : I → E →ₗ[ℂ] E) : Submodule ℂ E where
  carrier := {x | ∀ i, X i x = x}
  zero_mem' := fun _ ↦ map_zero _
  add_mem' := fun {x y} hx hy i ↦ by rw [map_add, hx i, hy i]
  smul_mem' := fun c x hx i ↦ by rw [map_smul, hx i]

variable [Fintype I] [Fintype J]

/-- Finite decompositions of a pair of oppositely oriented interfaces
and of a line between them. Each target summand occurs in some
decomposition. The operators are divided by their vacuum dimensions. -/
structure IsLineTransport (A : E →ₗ[ℂ] F) (B : F →ₗ[ℂ] E)
    (X : I → E →ₗ[ℂ] E) (Y : J → F →ₗ[ℂ] F) : Prop where
  contractive : ∀ x, ‖A x‖ ≤ ‖x‖
  summand : ∀ j y, ‖Y j y‖ ≤ ‖y‖
  reverse : ∃ w : I → ℝ, (∑ i, w i) = 1 ∧
    ∀ x, B (A x) = ∑ i, (w i : ℂ) • X i x
  covers : ∀ j, ∃ (i : I) (w : J → ℝ), 0 ≤ w ∧ (∑ k, w k) = 1 ∧ 0 < w j ∧
    ∀ y, A (X i (B y)) = ∑ k, (w k : ℂ) • Y k y

namespace IsLineTransport

variable {A : E →ₗ[ℂ] F} {B : F →ₗ[ℂ] E}
  {X : I → E →ₗ[ℂ] E} {Y : J → F →ₗ[ℂ] F}

/-- Returning through the interface fixes every neutral vector. -/
theorem back (h : IsLineTransport A B X Y) {x : E} (hx : x ∈ neutralFields X) :
    B (A x) = x := by
  obtain ⟨w, hw, action⟩ := h.reverse
  change ∀ i, X i x = x at hx
  rw [action]
  simp_rw [hx]
  rw [← Finset.sum_smul, ← Complex.ofReal_sum, hw, Complex.ofReal_one, one_smul]

/-- An individual summand fixes a transported invariant field, even
when several independent summands occur in the same transport. -/
theorem maps_neutral (h : IsLineTransport A B X Y) {x : E} (hx : x ∈ neutralFields X) :
    A x ∈ neutralFields Y := by
  intro j
  obtain ⟨i, w, hw, total, pos, action⟩ := h.covers j
  refine fixed_of_mean (A x) (fun k ↦ Y k (A x)) w hw total
    (fun k ↦ h.summand k (A x)) ?_ pos
  rw [← action, h.back hx]
  change ∀ i, X i x = x at hx
  rw [hx]

/-- Transport in both directions identifies the neutral spaces
isometrically. This needs only the finite lists of decompositions. -/
def neutralEquiv (h : IsLineTransport A B X Y) (k : IsLineTransport B A Y X) :
    neutralFields X ≃ₗᵢ[ℂ] neutralFields Y where
  toFun x := ⟨A x.val, h.maps_neutral x.property⟩
  invFun y := ⟨B y.val, k.maps_neutral y.property⟩
  map_add' x y := Subtype.ext (map_add A x.val y.val)
  map_smul' c x := Subtype.ext (map_smul A c x.val)
  left_inv x := Subtype.ext (h.back x.property)
  right_inv y := Subtype.ext (k.back y.property)
  norm_map' x := by
    change ‖A x.val‖ = ‖x.val‖
    have reverse := k.contractive (A x.val)
    rw [h.back x.property] at reverse
    exact le_antisymm (h.contractive _) reverse

end IsLineTransport

end ChargeSpectrum

end
