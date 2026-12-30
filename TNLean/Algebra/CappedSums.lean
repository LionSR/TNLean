/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Logic.Function.Iterate
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Nat

/-!
# Concavity of capped window sums

On any finite permutation, count the marks in each forward window,
with multiplicities, up to a fixed cap. The total is concave in
the window length. In particular shortening the window by a fraction
`r` loses at most the same fraction of the capped total.
-/

@[expose] public section

open Finset

namespace Equiv.Perm

variable {α : Type*} [Fintype α] (e : Equiv.Perm α) (f : α → ℕ) (m : ℕ) {k l : ℕ}

/-- Total number of marks in length-`l` windows, counting at most `m`
per window and including each starting site once. -/
def cappedSum (l : ℕ) : ℕ :=
  ∑ a, min (∑ i ∈ range l, f (e^[i] a)) m

theorem cappedSum_mono : Monotone (e.cappedSum f m) := by
  intro k l h
  exact sum_le_sum fun a _ ↦ min_le_min (sum_le_sum_of_subset (range_mono h)) le_rfl

/-- The total marginal gain decreases with the length. -/
theorem cappedSum_concave (h : k ≤ l) :
    e.cappedSum f m (l + 1) + e.cappedSum f m k ≤
      e.cappedSum f m (k + 1) + e.cappedSum f m l := by
  have hs (t : ℕ) : e.cappedSum f m t =
      ∑ a, min (∑ i ∈ range t, f (e^[i] (e a))) m :=
    (Equiv.sum_comp e (fun a ↦ min (∑ i ∈ range t, f (e^[i] a)) m)).symm
  rw [hs k, hs l, cappedSum, cappedSum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun a _ ↦ ?_
  rw [sum_range_succ', sum_range_succ']
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  have hr : (∑ i ∈ range k, f (e^[i] (e a))) ≤ ∑ i ∈ range l, f (e^[i] (e a)) :=
    sum_le_sum_of_subset (range_mono h)
  omega

private theorem gain_le (h : k ≤ l) : k * (e.cappedSum f m (l + 1) - e.cappedSum f m l) ≤
    e.cappedSum f m k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul]
    have hi := ih (by omega)
    have hc := e.cappedSum_concave f m (k := k) (l := l) (by omega)
    have ht := e.cappedSum_mono f m (Nat.le_add_right k 1)
    omega

/-- The mean capped count per step is nonincreasing. -/
theorem cappedSum_cross (h : k ≤ l) :
    k * e.cappedSum f m l ≤ l * e.cappedSum f m k := by
  induction l, h using Nat.le_induction with
  | base => exact le_rfl
  | succ l h ih =>
    have hd := e.gain_le f m h
    rw [Nat.mul_sub] at hd
    rw [Nat.succ_mul]
    omega

/-- **Fractional loss estimate** for an arbitrary cap. -/
theorem cappedSum_loss (h : k ≤ l) :
    l * (e.cappedSum f m l - e.cappedSum f m k) ≤ (l - k) * (Fintype.card α * m) := by
  have hmax : e.cappedSum f m l ≤ Fintype.card α * m := by
    simpa only [cappedSum, card_univ, nsmul_eq_mul, Nat.cast_id] using
      sum_le_card_nsmul univ (fun a ↦ min (∑ i ∈ range l, f (e^[i] a)) m) m
        (fun a _ ↦ min_le_right _ _)
  refine le_trans ?_ (Nat.mul_le_mul_left (l - k) hmax)
  rw [Nat.mul_sub, Nat.sub_mul]
  exact Nat.sub_le_sub_left (e.cappedSum_cross f m h) _

end Equiv.Perm
