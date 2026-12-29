/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Sum

/-!
# Counting supports with constraints on the order of an interaction

Project results for the finite-range extension of Hastings, arXiv:0705.2024v4,
lines 88–96. Separate the number of forced sites from the number of free sites.
For a fixed order the counts are polynomials in the range.
-/

@[expose] public section

open Finset

namespace ManyBody

/-- Subsets of `n` free sites with `t` further sites forced, subject to a
condition on the final number of sites. -/
def profileCount (P : ℕ → Prop) [DecidablePred P] (t n : ℕ) : ℕ :=
  ∑ i ∈ range (n + 1), if P (i + t) then n.choose i else 0

/-- Count the allowed subsets by their cardinality. -/
theorem card_powerset_filter_profile {α : Type*} (W : Finset α)
    (P : ℕ → Prop) [DecidablePred P] (t : ℕ) :
    (W.powerset.filter fun S ↦ P (S.card + t)).card = profileCount P t W.card := by
  rw [card_filter, sum_powerset, profileCount]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [sum_congr rfl (g := fun _ ↦ if P (i + t) then 1 else 0)
    (fun S hS ↦ by rw [(mem_powersetCard.mp hS).2]), sum_const, card_powersetCard]
  split <;> simp

/-- Adding free sites can only increase the number of choices. -/
theorem profileCount_mono (P : ℕ → Prop) [DecidablePred P] (t : ℕ) :
    Monotone (profileCount P t) := by
  intro n m h
  refine le_trans ?_ (sum_le_sum_of_subset (range_mono (Nat.succ_le_succ h)))
  refine sum_le_sum fun i _ ↦ ?_
  split
  · exact Nat.choose_le_choose _ h
  · exact le_rfl

/-- With unrestricted order every free site is a bit. -/
@[simp] theorem profileCount_true (t n : ℕ) :
    profileCount (fun _ ↦ True) t n = 2 ^ n := by
  simp [profileCount, Nat.sum_range_choose]

/-- At fixed order only one binomial coefficient contributes. -/
theorem profileCount_eq_choose (k t n : ℕ) :
    profileCount (· = k + t) t n = n.choose k := by
  unfold profileCount
  rw [sum_eq_single k]
  · simp
  · exact fun i _ hi ↦ ite_eq_right (by omega)
  · intro hk
    rw [mem_range] at hk
    simp [Nat.choose_eq_zero_of_lt (show n < k by omega)]

/-- Upper bound at one site. Either that site is the minimum, or there are
two forced sites with at most `R` choices of the minimum. -/
def chainSiteProfile (R : ℕ) (P : ℕ → Prop) [DecidablePred P] : ℕ :=
  profileCount P 1 R + R * profileCount P 2 (R - 1)

/-- Upper bound at a cut. For each possible minimum, remove the supports
entirely to its left-hand side. -/
def chainCutProfile (R : ℕ) (P : ℕ → Prop) [DecidablePred P] : ℕ :=
  ∑ i ∈ range R, (profileCount P 1 R - profileCount P 1 i)

/-- A bulk site sees `k+1` choices of its position in a sorted support. -/
theorem chainSiteProfile_eq (R k : ℕ) :
    chainSiteProfile R (· = k + 1) = (k + 1) * R.choose k := by
  rw [chainSiteProfile, profileCount_eq_choose, add_mul, one_mul, add_comm]
  congr 1
  cases k with
  | zero => simp [profileCount]
  | succ j =>
    cases R with
    | zero => simp
    | succ n =>
      rw [show j.succ + 1 = j + 2 from rfl, profileCount_eq_choose, Nat.succ_sub_one]
      rw [Nat.add_one_mul_choose_eq, mul_comm]

private theorem sum_choose (R k : ℕ) : ∑ i ∈ range R, i.choose k = R.choose (k + 1) := by
  induction R with
  | zero => simp
  | succ R ih => rw [sum_range_succ, ih, Nat.choose_succ_succ, add_comm]

/-- Exact cut coefficient `k binom(R+1,k+1)` for interactions of order `k+1`. -/
theorem chainCutProfile_eq (R k : ℕ) :
    chainCutProfile R (· = k + 1) = k * (R + 1).choose (k + 1) := by
  have h : chainCutProfile R (· = k + 1) + R.choose (k + 1) = R * R.choose k := by
    unfold chainCutProfile
    rw [← sum_choose, ← sum_add_distrib]
    have he : ∀ i ∈ range R, profileCount (· = k + 1) 1 R -
        profileCount (· = k + 1) 1 i + i.choose k = R.choose k := by
      intro i hi
      rw [profileCount_eq_choose, profileCount_eq_choose]
      exact Nat.sub_add_cancel (Nat.choose_le_choose _ (mem_range.mp hi).le)
    rw [sum_congr rfl he, sum_const, card_range, Nat.nsmul_eq_mul]
  have he := Nat.add_one_mul_choose_eq R k
  rw [add_mul, one_mul, mul_add, mul_one, mul_comm _ k] at he
  have : (R + 1).choose (k + 1) = R.choose k + R.choose (k + 1) := Nat.choose_succ_succ R k
  omega

end ManyBody
