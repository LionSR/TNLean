/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusSweep.Power
public import TNLean.PEPS.Approximation.TorusSweep.Detection

/-!
# Filtering energy without a gap assumption

One symmetric round ends in an ordinary pass. Detectability
bounds the final energy by the loss of that round. Convexity
bounds the loss by the average over all rounds.
-/

@[expose] public section

open scoped InnerProductSpace

namespace TNLean.PEPS.TorusSweep

open ContinuousLinearMap

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {a : ι → E →L[ℂ] E} {l s : List ι} {x y : E} {d t : ℕ}

/-- A symmetric round pays at least the loss of its last pass. -/
theorem detect_round (ha : Effects a) (hd : Degree a d) (hn : l.Nodup) (x : E) :
    cost a l (roundTrip a l x) ≤
      ((d : ℝ) + 1) ^ 2 * (‖x‖ ^ 2 - ‖roundTrip a l x‖ ^ 2) := by
  rw [roundTrip, mul_apply_eq_comp, ← pass_reverse]
  refine (detect ha hd hn _).trans ?_
  exact mul_le_mul_of_nonneg_left
    (sub_le_sub (pow_le_pow_left₀ (norm_nonneg _) (ha.pass_apply_le _ _) 2) le_rfl) (sq_nonneg _)

/-- **Energy after t symmetric rounds.** The initial vector need
not be near a common ground space. The total energy in all tests
decays at least at the inverse of the number of rounds. -/
theorem filtered_energy (ha : Effects a) (hd : Degree a d) (hn : l.Nodup)
    (t : ℕ) (x : E) :
    (t : ℝ) * cost a l ((roundTrip a l ^ t) x) ≤
      ((d : ℝ) + 1) ^ 2 * (‖x‖ ^ 2 - ‖(roundTrip a l ^ t) x‖ ^ 2) := by
  cases t with
  | zero => simp
  | succ t =>
    let K := roundTrip a l
    have he := detect_round ha hd hn ((K ^ t) x)
    change cost a l (K ((K ^ t) x)) ≤
      ((d : ℝ) + 1) ^ 2 * (‖(K ^ t) x‖ ^ 2 - ‖K ((K ^ t) x)‖ ^ 2) at he
    rw [← mul_apply_eq_comp, ← pow_succ'] at he
    rw [Nat.cast_succ]
    refine (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (t : ℝ) + 1)).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left
      (last_loss (roundTrip_nonneg a l).isSelfAdjoint t x) (sq_nonneg _)

theorem filtered_cost_le (ha : Effects a) (hd : Degree a d) (hn : l.Nodup)
    (ht : 0 < t) (hx : ‖x‖ ≤ 1) :
    cost a l (pass a (schedule l t) x) ≤ ((d : ℝ) + 1) ^ 2 / t := by
  rw [pass_schedule, le_div_iff₀ (by positivity : 0 < (t : ℝ)), mul_comm]
  refine (filtered_energy ha hd hn _ _).trans ?_
  exact mul_le_of_le_one_right (sq_nonneg _)
    ((sub_le_self _ (sq_nonneg _)).trans (pow_le_one₀ (norm_nonneg _) hx))

/-- Conversely, every subword nearly preserves a low-energy input. -/
theorem Effects.schedule_defect (ha : Effects a) (hs : s.Sublist (schedule l t)) (x : E) :
    ‖x - pass a s x‖ ^ 2 ≤ 2 * t * cost a l x :=
  (ha.sublist_defect hs x).trans_eq (cost_schedule _ _ _ _)

end TNLean.PEPS.TorusSweep
