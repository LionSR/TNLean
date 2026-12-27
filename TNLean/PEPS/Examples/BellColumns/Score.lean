/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Examples.BellColumns.Encoding
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Fin

/-!
# The diagonal comparison in a column

The oriented hopping estimate counts each transition from hole to particle
twice and subtracts each reverse transition. A pin of strength two at the
bottom then leaves the two endpoint occupations plus the number of starts
of occupied runs above the bottom.
-/

@[expose] public section

open Finset

namespace BellColumns

variable {n : ℕ}

/-- A nonempty block starting immediately above an empty site. -/
def start (u v : Spin) : ℝ := if u = hole ∧ v ≠ hole then 1 else 0

/-- The lower bound from the bottom pin and all the bonds of one column. -/
def score (x : Fin (n + 1) → Spin) : ℝ :=
  (if x 0 = hole then 0 else 2) +
    ∑ k : Fin n, (2 * start (x k.castSucc) (x k.succ) - start (x k.succ) (x k.castSucc))

private theorem score_eq (x : Fin (n + 1) → Spin) :
    score x = (if x 0 = hole then 0 else 1) + (if x (Fin.last n) = hole then 0 else 1) +
      ∑ k : Fin n, start (x k.castSucc) (x k.succ) := by
  let p (k) : ℝ := if x k = hole then 0 else 1
  have ht (u v) : 2 * start (x u) (x v) - start (x v) (x u) =
      p v - p u + start (x u) (x v) := by
    by_cases hu : x u = hole <;> by_cases hv : x v = hole <;> norm_num [start, p, hu, hv]
  have hb : (if x 0 = hole then (0 : ℝ) else 2) = 2 * p 0 := by
    by_cases h : x 0 = hole <;> simp [p, h]
  unfold score
  simp_rw [ht, sum_add_distrib, sum_sub_distrib, hb]
  change _ = p 0 + p (Fin.last n) + _
  linarith only [Fin.sum_univ_succ p, Fin.sum_univ_castSucc p]

private theorem start_nonneg (u v : Spin) : 0 ≤ start u v := by unfold start; split <;> simp

theorem score_nonneg (x : Fin (n + 1) → Spin) : 0 ≤ score x := by
  rw [score_eq]
  exact add_nonneg (add_nonneg (by split <;> simp) (by split <;> simp))
    (sum_nonneg fun _ _ ↦ start_nonneg _ _)

/-- A column containing any particle contributes at least one. -/
theorem one_le_score (x : Fin (n + 1) → Spin) (k) (hk : x k ≠ hole) : 1 ≤ score x := by
  induction k using Fin.induction with
  | zero =>
    rw [score_eq, ite_eq_right hk]
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by split <;> simp))
      (sum_nonneg fun _ _ ↦ start_nonneg _ _)
  | succ k ih =>
    by_cases h : x k.castSucc = hole
    · rw [score_eq]
      apply le_add_of_nonneg_of_le (add_nonneg (by split <;> simp) (by split <;> simp))
      refine le_trans ?_ (single_le_sum (fun _ _ ↦ start_nonneg _ _) (mem_univ k))
      simp [start, h, hk]
    · exact ih h

end BellColumns
