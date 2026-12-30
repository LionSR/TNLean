/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Data.Finset.Card
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.SuccPred
import Mathlib.Order.SuccPred.Nat

/-!
# Minimum intervals of discretely convex functions

For a sequence with nondecreasing increments, counting negative and
nonpositive increments finds the left and right endpoints of the
minimum. All higher values can be bounded using just the two neighbours
of this interval. The characterization includes minima at an endpoint
and constant sequences.
-/

@[expose] public section

open Finset

/-- An interval of consecutive minima, with strict decrease before it
and strict increase afterwards. -/
structure IsMinimumInterval (F : ℕ → ℝ) (N l u : ℕ) : Prop where
  le : l ≤ u
  upper : u ≤ N
  before : ∀ i < l, F (i + 1) < F i
  within : ∀ i, l ≤ i → i < u → F (i + 1) = F i
  after : ∀ i, u ≤ i → i < N → F i < F (i + 1)

namespace IsMinimumInterval

variable {F : ℕ → ℝ} {N l u k : ℕ}

/-- For nondecreasing increments it suffices to test the interior and
the two neighbours of a proposed minimum interval. -/
theorem of_monotone (h : MonotoneOn (fun i ↦ F (i + 1) - F i) (Set.Iio N))
    (hl : l ≤ u) (hu : u ≤ N) (h₁ : 0 < l → F l < F (l - 1))
    (h₂ : ∀ i, l ≤ i → i < u → F (i + 1) = F i) (h₃ : u < N → F u < F (u + 1)) :
    IsMinimumInterval F N l u where
  le := hl
  upper := hu
  before i hi := by
    have hi' : i ∈ Set.Iio N := hi.trans_le (hl.trans hu)
    have ht := h hi' (show l - 1 ∈ Set.Iio N by simp; omega) (show i ≤ l - 1 by omega)
    dsimp only at ht
    rw [Nat.sub_add_cancel (by omega : 1 ≤ l)] at ht
    exact sub_neg.mp (ht.trans_lt (sub_neg.mpr (h₁ (by omega))))
  within := h₂
  after i hi hi' := by
    have hu' := hi.trans_lt hi'
    exact sub_pos.mp ((sub_pos.mpr (h₃ hu')).trans_le
      (h (show u ∈ Set.Iio N from hu') (show i ∈ Set.Iio N from hi') hi))

private theorem initial (P : ℕ → Prop) [DecidablePred P]
    (h : ∀ i j, i ≤ j → j < N → P j → P i) (hk : k < N) :
    k < ((range N).filter P).card ↔ P k := by
  constructor
  · intro hc
    by_contra hp
    have hs : (range N).filter P ⊆ range k := by
      intro j hj
      obtain ⟨hj, he⟩ := mem_filter.mp hj
      exact mem_range.mpr (lt_of_not_ge fun hge ↦ hp (h k j hge (mem_range.mp hj) he))
    exact hc.not_ge ((card_le_card hs).trans_eq (card_range k))
  intro hp
  have hs : range (k + 1) ⊆ (range N).filter P := by
    intro j hj
    have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
    exact mem_filter.mpr ⟨mem_range.mpr (hj'.trans_lt hk), h j k hj' hk hp⟩
  exact Nat.lt_of_succ_le ((card_range _).symm.trans_le (card_le_card hs))

/-- Counting the strictly negative and the nonpositive increments
locates every minimum, including all ties. -/
theorem of_count {d : ℕ → ℝ} {a : ℝ} (hd : MonotoneOn d (Set.Iio N))
    (he : ∀ i < N, F (i + 1) - F i = d i - a) :
    IsMinimumInterval F N ((range N).filter fun i ↦ d i < a).card
      ((range N).filter fun i ↦ d i ≤ a).card := by
  have hl : ((range N).filter fun i ↦ d i < a).card ≤
      ((range N).filter fun i ↦ d i ≤ a).card :=
    card_le_card (monotone_filter_right _ fun _ _ h ↦ h.le)
  have hu : ((range N).filter fun i ↦ d i ≤ a).card ≤ N :=
    (card_filter_le _ _).trans_eq (card_range _)
  have h₁ {i} (hi : i < N) := initial (fun j ↦ d j < a)
    (fun x y hxy hy h ↦ (hd (show x ∈ Set.Iio N from hxy.trans_lt hy) hy hxy).trans_lt h) hi
  have h₂ {i} (hi : i < N) := initial (fun j ↦ d j ≤ a)
    (fun x y hxy hy h ↦ (hd (show x ∈ Set.Iio N from hxy.trans_lt hy) hy hxy).trans h) hi
  refine ⟨hl, hu, ?_, ?_, ?_⟩
  · intro i hi
    have hi' := hi.trans_le (hl.trans hu)
    rw [← sub_neg, he _ hi']
    exact sub_neg.mpr ((h₁ hi').mp hi)
  · intro i hi hi'
    have hiN := hi'.trans_le hu
    rw [← sub_eq_zero, he _ hiN, sub_eq_zero]
    exact le_antisymm ((h₂ hiN).mp hi') (le_of_not_gt (mt (h₁ hiN).mpr hi.not_gt))
  intro i hi hi'
  rw [← sub_pos, he _ hi']
  exact sub_pos.mpr (lt_of_not_ge (mt (h₂ hi').mpr hi.not_gt))

theorem eq (h : IsMinimumInterval F N l u) (hl : l ≤ k) (hu : k ≤ u) : F k = F l := by
  induction k, hl using Nat.le_induction with
  | base => rfl
  | succ i hi ih => exact (h.within _ hi hu).trans (ih (by omega))

theorem left_le (h : IsMinimumInterval F N l u) (hk : k < l) : F (l - 1) ≤ F k := by
  have ha : AntitoneOn F (Set.Iic l) := by
    refine antitoneOn_of_add_one_le (Set.ordConnected_Iic) fun i _ _ hi ↦ ?_
    exact (h.before i hi).le
  exact ha (show k ∈ Set.Iic l from hk.le) (show l - 1 ∈ Set.Iic l from Nat.sub_le _ _)
    (by omega)

theorem right_le (h : IsMinimumInterval F N l u) (hk : u < k) (hkN : k ≤ N) :
    F (u + 1) ≤ F k := by
  have hm : MonotoneOn F (Set.Icc u N) := by
    refine monotoneOn_of_le_add_one Set.ordConnected_Icc fun i _ hi hi' ↦ ?_
    exact (h.after i hi.1 hi'.2).le
  exact hm ⟨by omega, by omega⟩ ⟨hk.le, hkN⟩ hk

theorem lt_left (h : IsMinimumInterval F N l u) (hl : 0 < l) : F l < F (l - 1) := by
  simpa only [Nat.sub_add_cancel hl] using h.before (l - 1) (by omega)

theorem lt_right (h : IsMinimumInterval F N l u) (hu : u < N) : F l < F (u + 1) :=
  (h.eq h.le le_rfl).symm.trans_lt (h.after u le_rfl hu)

theorem min_le (h : IsMinimumInterval F N l u) (hk : k ≤ N) : F l ≤ F k := by
  rcases lt_or_ge k l with hl | hl
  · exact (h.lt_left (by omega)).le.trans (h.left_le hl)
  rcases le_or_gt k u with hu | hu
  · exact (h.eq hl hu).ge
  exact (h.lt_right (hu.trans_le hk)).le.trans (h.right_le hu hk)

theorem eq_iff (h : IsMinimumInterval F N l u) (hk : k ≤ N) :
    F k = F l ↔ l ≤ k ∧ k ≤ u := by
  refine ⟨fun he ↦ ?_, fun he ↦ h.eq he.1 he.2⟩
  constructor
  · exact le_of_not_gt fun hl ↦ he.symm.not_lt ((h.lt_left (by omega)).trans_le (h.left_le hl))
  exact le_of_not_gt fun hu ↦ he.symm.not_lt ((h.lt_right (hu.trans_le hk)).trans_le
    (h.right_le hu hk))

end IsMinimumInterval
