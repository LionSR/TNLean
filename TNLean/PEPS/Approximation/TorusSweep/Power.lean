/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusSweep.Pass
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# The loss in the last round

For a self-adjoint operator the squared norms of successive
iterates form a convex sequence. Hence for a contraction the
last loss is at most the average loss.
-/

@[expose] public section

open scoped InnerProductSpace

namespace TNLean.PEPS.TorusSweep

open ContinuousLinearMap

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {a : ι → E →L[ℂ] E} {l s : List ι} {x y : E} {d t : ℕ}

variable {K : E →L[ℂ] E}

theorem loss_decreases (h : IsSelfAdjoint K) (x : E) :
    ‖K x‖ ^ 2 - ‖K (K x)‖ ^ 2 ≤ ‖x‖ ^ 2 - ‖K x‖ ^ 2 := by
  have he : ⟪K x, K x⟫_ℂ = ⟪x, K (K x)⟫_ℂ := h.isSymmetric x (K x)
  have ht := sq_nonneg ‖x - K (K x)‖
  rw [norm_sub_sq (𝕜 := ℂ), ← he, inner_self_eq_norm_sq] at ht
  linarith

theorem last_loss (h : IsSelfAdjoint K) (t : ℕ) (x : E) :
    (↑t + 1 : ℝ) * (‖(K ^ t) x‖ ^ 2 - ‖(K ^ (t + 1)) x‖ ^ 2) ≤
      ‖x‖ ^ 2 - ‖(K ^ (t + 1)) x‖ ^ 2 := by
  induction t with
  | zero => simp
  | succ t ih =>
    have he := loss_decreases h ((K ^ t) x)
    rw [← mul_apply_eq_comp, ← pow_succ', ← mul_apply_eq_comp, ← pow_succ'] at he
    rw [Nat.cast_succ, add_mul, one_mul]
    linarith [mul_le_mul_of_nonneg_left he (show 0 ≤ (t : ℝ) + 1 by positivity)]

/-- A pass paired with its adjoint, in the order whose last action
is the original pass. -/
noncomputable def roundTrip (a : ι → E →L[ℂ] E) (l : List ι) :=
  pass a l * star (pass a l)

theorem roundTrip_nonneg (a : ι → E →L[ℂ] E) (l : List ι) :
    0 ≤ roundTrip a l := mul_star_self_nonneg _

theorem Effects.roundTrip_norm (h : Effects a) (l : List ι) :
    ‖roundTrip a l‖ ≤ 1 := by
  refine (norm_mul_le _ _).trans ?_
  rw [norm_star]
  exact (mul_le_of_le_one_left (norm_nonneg _) (h.pass_norm _)).trans (h.pass_norm _)

theorem Effects.roundTrip_le_one (h : Effects a) (l : List ι) :
    roundTrip a l ≤ 1 :=
  (CStarAlgebra.norm_le_one_iff_of_nonneg _ (roundTrip_nonneg _ _)).mp (h.roundTrip_norm _)

/-- The circuit word for a power, with every round written explicitly. -/
def schedule (l : List ι) : ℕ → List ι
  | 0 => []
  | t + 1 => (l ++ l.reverse) ++ schedule l t

theorem pass_schedule (a : ι → E →L[ℂ] E) (l : List ι) (t : ℕ) :
    pass a (schedule l t) = roundTrip a l ^ t := by
  induction t with
  | zero => simp [schedule]
  | succ t ih =>
    rw [schedule, pass_append, pass_append, pass_reverse, ih, pow_succ']
    rfl

omit [CompleteSpace E] in
theorem cost_schedule (a : ι → E →L[ℂ] E) (l : List ι) (t : ℕ) (x : E) :
    cost a (schedule l t) x = 2 * t * cost a l x := by
  induction t with
  | zero => simp [schedule]
  | succ t ih =>
    rw [schedule, cost_append, cost_append, cost_reverse, ih, Nat.cast_succ]
    ring

end TNLean.PEPS.TorusSweep
