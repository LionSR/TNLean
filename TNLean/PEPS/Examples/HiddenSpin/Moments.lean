/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Fluctuations after averaging independent spins

Conditioned on all virtual labels of a diagonal PEPS, the hidden spins at different vertices
are independent. Replacing each spin by its conditional mean preserves all mixed moments on
distinct vertices. The loss of the second moment of their sum is exactly the sum of the
one-site conditional variances. We keep all product weights unnormalized.
-/

@[expose] public section

noncomputable section

namespace TNLean.PEPS.HiddenSpin

variable {α V : Type*} [Fintype α] [Nonempty α]

/-- Mean of `x` with respect to the one-site weights `w`. -/
def mean (w x : α → ℝ) : ℝ := (∑ a, w a * x a) / ∑ a, w a

lemma abs_mean_le_one {w x : α → ℝ} (hw : ∀ a, 0 < w a) (hx : ∀ a, |x a| ≤ 1) :
    |mean w x| ≤ 1 := by
  have hp := Finset.sum_pos (s := Finset.univ) (fun a _ ↦ hw a) Finset.univ_nonempty
  rw [mean, abs_div, abs_of_pos hp, div_le_one hp]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
  rw [abs_mul, abs_of_pos (hw a)]
  exact mul_le_of_le_one_right (hw a).le (hx a)

variable [Fintype V] [DecidableEq V] {w : V → α → ℝ}
  (hw : ∀ v a, 0 < w v a) (x : V → α → ℝ)

include hw

/-- Product moments under independent positive site weights. -/
theorem sum_prod_mul_prod_eq :
    (∑ s : V → α, (∏ v, w v (s v)) * ∏ v, x v (s v)) =
      (∏ v, ∑ a, w v a) * ∏ v, mean (w v) (x v) := by
  simp only [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun v a ↦ w v a * x v a)]
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  have hp := Finset.sum_pos (s := Finset.univ) (fun a _ ↦ hw v a) Finset.univ_nonempty
  rw [mean, mul_div_cancel₀ _ hp.ne']

private lemma oneMoment (i : V) :
    (∑ s : V → α, (∏ v, w v (s v)) * x i (s i)) =
      (∏ v, ∑ a, w v a) * mean (w i) (x i) := by
  have h (v : V) :
      mean (w v) (fun a ↦ if i = v then x v a else 1) =
        if i = v then mean (w v) (x v) else 1 := by
    have hp := Finset.sum_pos (s := Finset.univ) (fun a _ ↦ hw v a) Finset.univ_nonempty
    by_cases he : i = v
    · simp [he]
    · simp [he, mean, hp.ne']
  simpa only [h, Fintype.prod_ite_eq] using
    sum_prod_mul_prod_eq hw (fun v a ↦ if i = v then x v a else 1)

/-- The expected total spin in a product measure. -/
theorem sum_prod_mul_sum_eq :
    (∑ s : V → α, (∏ v, w v (s v)) * ∑ v, x v (s v)) =
      (∏ v, ∑ a, w v a) * ∑ v, mean (w v) (x v) := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact oneMoment hw x i

/-- Only the diagonal of the two-spin moment matrix needs a variance correction. -/
theorem sum_prod_mul_pair_eq (i j : V) :
    (∑ s : V → α, (∏ v, w v (s v)) * (x i (s i) * x j (s j))) =
      (∏ v, ∑ a, w v a) * (mean (w i) (x i) * mean (w j) (x j) +
        if i = j then mean (w i) (fun a ↦ x i a ^ 2) - mean (w i) (x i) ^ 2 else 0) := by
  by_cases he : i = j
  · subst j
    rw [ite_eq_left rfl, ← sq, add_sub_cancel]
    simp only [sq]
    exact oneMoment hw (fun v a ↦ x v a * x v a) i
  have h (v : V) :
      mean (w v) (fun a ↦ (if i = v then x v a else 1) * (if j = v then x v a else 1)) =
        (if i = v then mean (w v) (x v) else 1) *
        (if j = v then mean (w v) (x v) else 1) := by
    have hp := Finset.sum_pos (s := Finset.univ) (fun a _ ↦ hw v a) Finset.univ_nonempty
    by_cases hi : i = v
    · subst v
      simp [Ne.symm he]
    by_cases hj : j = v
    · simp [hi, hj]
    · simp [hi, hj, mean, hp.ne']
  rw [ite_eq_right he, add_zero]
  simpa only [h, Finset.prod_mul_distrib, Fintype.prod_ite_eq] using
    sum_prod_mul_prod_eq hw (fun v a ↦
      (if i = v then x v a else 1) * (if j = v then x v a else 1))

/-- The second moment of the total spin splits into the square of its mean and the
sum of the one-site variances. -/
theorem sum_prod_mul_sum_sq_eq :
    (∑ s : V → α, (∏ v, w v (s v)) * (∑ v, x v (s v)) ^ 2) =
      (∏ v, ∑ a, w v a) * ((∑ v, mean (w v) (x v)) ^ 2 +
        ∑ v, (mean (w v) (fun a ↦ x v a ^ 2) - mean (w v) (x v) ^ 2)) := by
  simp only [sq (∑ _, _), Finset.sum_mul_sum]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_lhs =>
    enter [2, i]
    rw [Finset.sum_comm]
  simp only [sum_prod_mul_pair_eq hw x, ← Finset.mul_sum, Finset.sum_add_distrib,
    Fintype.sum_ite_eq]

end TNLean.PEPS.HiddenSpin
