/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusSweep.Bridge

/-!
# Comparing with an isolated sector

A quadratic lower bound controls the component of the filtered
vector outside a proposed sector. Two consequences will be useful.
An orthogonal transition is small. If the transition survives,
the sector contains a vector close to a localized contraction.
-/

@[expose] public section

open scoped InnerProductSpace

namespace TNLean.PEPS.TorusSweep

open ContinuousLinearMap

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {a : ι → E →L[ℂ] E} {l s : List ι} {x y : E} {d t : ℕ}

variable {L : List (List ι)} {f : ι → ℕ} {g b : ℕ}

variable [Fintype ι]

variable {S T : Finset ι} {η : ℝ}

variable {z : E} {P : E →L[ℂ] E} {ε δ γ β r : ℝ}

/-- A lower bound away from the image of a linear map. We allow
an additive error on the unit ball. -/
def Controls (a : ι → E →L[ℂ] E) (P : E →L[ℂ] E) (γ β : ℝ) : Prop :=
  ∀ v, ‖v‖ ≤ 1 → γ * ‖v - P v‖ ^ 2 ≤ budget a Finset.univ v + β

theorem Bridge.projection (h : Bridge a S x y z ε δ) (hc : Controls a P γ β)
    (hg : 0 < γ) : ‖z - P z‖ ≤ Real.sqrt ((ε + β) / γ) := by
  apply Real.le_sqrt_of_sq_le
  rw [le_div_iff₀ hg, mul_comm]
  exact (hc _ h.norm).trans (add_le_add h.energy le_rfl)

theorem Bridge.transition (h : Bridge a S x y z ε δ) (hc : Controls a P γ β)
    (hg : 0 < γ) (hx : ‖x‖ ≤ 1) :
    ‖⟪x, y⟫_ℂ - ⟪x, P z⟫_ℂ‖ ≤ 2 * δ + Real.sqrt ((ε + β) / γ) := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ ⟪x, z⟫_ℂ _).trans (add_le_add ?_ ?_)
  · rw [norm_sub_rev]
    exact h.element
  rw [← inner_sub_right]
  exact (norm_inner_le_norm _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hx).trans
    (h.projection hc hg))

theorem Bridge.orthogonal (h : Bridge a S x y z ε δ) (hc : Controls a P γ β)
    (hg : 0 < γ) (hx : ‖x‖ ≤ 1) (ho : ⟪x, P z⟫_ℂ = 0) :
    ‖⟪x, y⟫_ℂ‖ ≤ 2 * δ + Real.sqrt ((ε + β) / γ) := by
  simpa only [ho, sub_zero] using h.transition hc hg hx

theorem Bridge.survives (h : Bridge a S x y z ε δ) (hc : Controls a P γ β)
    (hg : 0 < γ) (hx : ‖x‖ ≤ 1)
    (hr : r + 2 * δ + Real.sqrt ((ε + β) / γ) ≤ ‖⟪x, y⟫_ℂ‖) : r ≤ ‖P z‖ := by
  have he := h.transition hc hg hx
  have hb := (norm_inner_le_norm (𝕜 := ℂ) x (P z)).trans
    (mul_le_of_le_one_left (norm_nonneg _) hx)
  rw [norm_sub_rev] at he
  linarith [norm_le_norm_add_norm_sub ⟪x, P z⟫_ℂ ⟪x, y⟫_ℂ]

theorem Bridge.localized_projection (h : Bridge a S x y z ε δ) (hc : Controls a P γ β)
    (hg : 0 < γ) :
    ∃ p : List ι, (∀ i ∈ p, i ∈ S) ∧
      ‖P z - pass a p y‖ ≤ Real.sqrt ((ε + β) / γ) + δ := by
  obtain ⟨p, hp, he⟩ := h.localize
  refine ⟨p, hp, (norm_sub_le_norm_sub_add_norm_sub _ z _).trans (add_le_add ?_ he)⟩
  rw [norm_sub_rev]
  exact h.projection hc hg

end TNLean.PEPS.TorusSweep
