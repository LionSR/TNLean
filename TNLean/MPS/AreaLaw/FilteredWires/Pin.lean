/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.FilteredWires.Transfer
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Pinning a pair of boundary Schmidt labels

A label specifies a pair of commuting projections with the same action on the
ground vector. Their product selects this label in both copies of a squared
norm. The left and right exterior words are estimated twice. The Hilbert norm
retains detectability decay. A representative on the exterior ray commutes
with the far projection and therefore gains the square root of the label
probability. Interpolation gives its fourth root in a squared norm.
-/

@[expose] public section

noncomputable section

open InnerProductSpace ContinuousLinearMap
open scoped InnerProductSpace

namespace TNLean.MPS.AreaLaw.FilteredWires

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {Ω : E}

/-- The two Schmidt projections on opposite rays. The near ray is the one
outside the region. The trivial pair of identities covers an absent cut. -/
structure Pin (Ω : E) where
  near : E →L[ℂ] E
  far : E →L[ℂ] E
  near_proj : IsStarProjection near
  far_proj : IsStarProjection far
  commute : Commute near far
  agree : near Ω = far Ω

namespace Pin

/-- Selection of the same label in the bra and the ket. -/
def select (p : Pin Ω) := p.near * p.far

/-- The probability of this label in the input wire. -/
def prob (p : Pin Ω) : ℝ := ‖p.far Ω‖ ^ 2

theorem prob_nonneg (p : Pin Ω) : 0 ≤ p.prob := sq_nonneg _

/-- A missing pin. -/
def trivial (Ω : E) : Pin Ω :=
  ⟨1, 1, IsStarProjection.one _, IsStarProjection.one _, Commute.refl _, rfl⟩

@[simp]
theorem select_trivial (Ω : E) : (trivial Ω).select = 1 := one_mul _

theorem prob_trivial (hΩ : ‖Ω‖ = 1) : (trivial Ω).prob = 1 := by
  change ‖Ω‖ ^ 2 = 1
  rw [hΩ, one_pow]

theorem isStarProjection_select (p : Pin Ω) : IsStarProjection p.select :=
  p.near_proj.mul p.far_proj p.commute

/-- A pin on the wire is equivalent to a sandwich by the physical projection
on the exterior ray. This is the matrix-unit insertion identity. -/
theorem select_apply (p : Pin Ω) {X : E →L[ℂ] E} (hx : Commute X p.far) :
    p.select (X Ω) = p.near (X (p.near Ω)) := by
  rw [select, mul_apply_eq_comp, ← mul_apply_eq_comp p.far, ← hx.eq, mul_apply_eq_comp, p.agree]

/-- Insertions at the two ends of a region select the physical sector
obtained by applying both exterior projections to the input. -/
theorem sandwich (p q : Pin Ω) {A B X : E →L[ℂ] E}
    (ha : Commute (adjoint A) p.far) (hb : Commute B q.far)
    (hap : Commute A q.near) (hbq : Commute B p.near)
    (hp : Commute X p.near) (hq : Commute X q.near)
    (hpq : Commute p.near q.near) :
    ⟪p.select (adjoint A Ω), X (q.select (B Ω))⟫_ℂ =
      ⟪p.near (q.near Ω), A (X (B (p.near (q.near Ω))))⟫_ℂ := by
  rw [p.select_apply ha, q.select_apply hb,
    IsStarProjection.inner_apply_left p.near_proj, adjoint_inner_left,
    ← mul_apply_eq_comp p.near X, ← hp.eq, mul_apply_eq_comp,
    ← mul_apply_eq_comp p.near q.near, hpq.eq, mul_apply_eq_comp,
    ← mul_apply_eq_comp p.near B, ← hbq.eq, mul_apply_eq_comp,
    ← mul_apply_eq_comp X q.near, hq.eq, mul_apply_eq_comp,
    ← mul_apply_eq_comp A q.near, hap.eq, mul_apply_eq_comp,
    ← IsStarProjection.inner_apply_left q.near_proj, ← mul_apply_eq_comp q.near p.near,
    ← hpq.eq, mul_apply_eq_comp]

variable {v : E} {F : Set (E →L[ℂ] E)} {s t : ℝ}

/-- The far projection passes through a representative of the ray. -/
theorem norm_select_le (p : Pin Ω) (hr : Ray Ω F v t) (hf : p.far ∈ F) :
    ‖p.select v‖ ≤ t * ‖p.far Ω‖ := by
  obtain ⟨A, rfl, hA, hc⟩ := hr
  rw [select, mul_apply_eq_comp, ← mul_apply_eq_comp p.far, ← (hc _ hf).eq, mul_apply_eq_comp]
  exact (IsStarProjection.norm_apply_le p.near_proj _).trans ((A.le_opNorm _).trans
    (mul_le_mul_of_nonneg_right hA (norm_nonneg _)))

/-- Interpolation between a Hilbert norm bound `s` and an exterior operator
bound `t`. In particular each subtracted vacuum costs only `√(2δ)` if
the clean-interval defect is at most `δ`. -/
theorem norm_select_le_interpolate (p : Pin Ω) (hs : ‖v‖ ≤ s)
    (hr : Ray Ω F v t) (hf : p.far ∈ F) :
    ‖p.select v‖ ≤ Real.sqrt (s * t) * p.prob ^ (1 / 4 : ℝ) := by
  have hn := (IsStarProjection.norm_apply_le p.isStarProjection_select v).trans hs
  have ht := p.norm_select_le hr hf
  have he : p.prob ^ (1 / 4 : ℝ) = Real.sqrt ‖p.far Ω‖ := by
    rw [prob, ← Real.rpow_natCast_mul (norm_nonneg _), Real.sqrt_eq_rpow]
    norm_num
  have hs0 := (norm_nonneg _).trans hn
  have ht0 : 0 ≤ t := by obtain ⟨A, _, h, _⟩ := hr; exact (norm_nonneg A).trans h
  rw [he, ← Real.sqrt_mul (mul_nonneg hs0 ht0), mul_assoc]
  exact Real.le_sqrt_of_sq_le (by rw [sq]; exact mul_le_mul hn ht (norm_nonneg _) hs0)

end Pin

end TNLean.MPS.AreaLaw.FilteredWires

end
