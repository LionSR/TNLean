/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusSwap.Residual
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# Extracting a low-energy direction from a filtered matrix element

The same word has two uses. Applied to the right vector it has
low total energy. Applied to its projection it changes very little,
so leakage from the sector has a visible overlap before filtering.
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

variable [Fintype ι]

/-- Costs for the residual, and the error on a single matrix element. -/
noncomputable def residualEnergy (d t : ℕ) (η ρ : ℝ) :=
  2 * (energyBound d t + η) / ρ ^ 2

noncomputable def visibility (t : ℕ) (η ρ : ℝ) := ρ ^ 2 - displacement t η

noncomputable def elementError (t : ℕ) (η ρ : ℝ) := ρ + 2 * displacement t (4 * η)

/-- A complete schedule almost fixes the physical sector. -/
theorem quiet_filter (h : Complete L) (ha : Effects a) (hq : Quiet a P η)
    (hx : ‖x‖ ≤ 1) (t : ℕ) :
    ‖P x - (roundTrip a L.flatten ^ t) (P x)‖ ≤ displacement t η := by
  rw [← pass_schedule]
  apply Real.le_sqrt_of_sq_le
  exact (h.subword ha (List.Sublist.refl _) (fun i _ ↦ Finset.mem_univ i) _).trans
    (mul_le_mul_of_nonneg_left (hq _ hx) (by positivity))

/-- Leakage at least `ρ` produces a normalized residual with explicit bounds. -/
theorem extract (h : Complete L) (ha : Effects a) (hd : Degree a d)
    (ht : 0 < t) (hp : IsStarProjection P) (hq : Quiet a P η)
    (hη : 0 ≤ η) (hv : ‖v‖ ≤ 1) (hρ : 0 < ρ)
    (hleak : ρ ≤ ‖(roundTrip a L.flatten ^ t) v - P ((roundTrip a L.flatten ^ t) v)‖) :
    ∃ w, Residual a P v w (residualEnergy d t η ρ) (visibility t η ρ) := by
  let F := roundTrip a L.flatten ^ t
  have h₀ : 0 ≤ F := CStarAlgebra.pow_nonneg _ _ (roundTrip_nonneg _ _)
  have h₁ : F ≤ 1 := by
    apply (CStarAlgebra.norm_le_one_iff_of_nonneg _ h₀).mp
    unfold F
    rw [← pass_schedule]
    exact ha.pass_norm _
  have hf : ‖F v‖ ≤ 1 := by
    unfold F
    rw [← pass_schedule]
    exact (ha.pass_apply_le _ _).trans hv
  refine normalize_residual hρ hleak ((remove_norm hp _).trans hf)
    (remove_zero hp _) ?_ ?_ ?_
  · exact (budget_sub ha _ _ _).trans (mul_le_mul_of_nonneg_left
      (add_le_add (h.output ha hd ht hv) (hq _ hf)) (by positivity))
  · unfold energyBound
    positivity
  exact (sub_le_sub (pow_le_pow_left₀ hρ.le hleak 2) le_rfl).trans
    (residual_overlap hp h₀ h₁ hv (quiet_filter h ha hq hf t))

/-- Local tests for one physical copy, possibly with other registers present. -/
structure SectorTests (a : ι → E →L[ℂ] E) (P : E →L[ℂ] E) (S T : Finset ι)
    (d t : ℕ) (η : ℝ) (v : E) : Prop where
  effects : Effects a
  degree : Degree a d
  rounds : 0 < t
  separation : ∃ (f : ι → ℕ) (g b : ℕ), RangeBound a f g ∧
    Bands f b (2 * t * (d + 1) * g) S T
  projection : IsStarProjection P
  quiet : Quiet a P η
  nonneg : 0 ≤ η
  norm : ‖v‖ ≤ 1
  right : budget a T v ≤ η

/-- If the matrix element is large, filtering has to leave substantial
norm outside the physical sector. -/
theorem SectorTests.element (h : SectorTests a P S T d t η v)
    (hρ : 0 < ρ) (hx : ‖x‖ ≤ 1) (hpx : P x = 0)
    (he : budget a S x ≤ 4 * η) :
    ‖⟪x, v⟫_ℂ‖ ≤ elementError t η ρ ∨
      ∃ w, Residual a P v w (residualEnergy d t η ρ) (visibility t η ρ) := by
  obtain ⟨L, hc, hl, hw⟩ := h.degree.layers
  obtain ⟨f, g, b, hr, hb⟩ := h.separation
  rw [← hw] at hb
  let z := (roundTrip a L.flatten ^ t) v
  obtain hlo | hhi := le_total ‖z - P z‖ ρ
  · left
    have hright := h.right.trans (show η ≤ 4 * η by linarith [h.nonneg])
    have hf := (filtered_element hc hl h.effects hr hb hx h.norm he hright).1
    have hsmall : ‖⟪x, z⟫_ℂ‖ ≤ ρ := by
      have hz : ⟪x, z - P z⟫_ℂ = ⟪x, z⟫_ℂ := by
        rw [inner_sub_right, ← IsStarProjection.inner_apply_left h.projection, hpx,
          inner_zero_left, sub_zero]
      rw [← hz]
      exact (norm_inner_le_norm _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hx).trans hlo)
    exact (norm_le_norm_add_norm_sub _ _).trans (add_le_add hsmall hf)
  exact Or.inr (extract hc h.effects h.degree h.rounds h.projection h.quiet h.nonneg h.norm hρ hhi)

end TNLean.PEPS.TorusSwap
