/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Weighted sampling of integer intervals

Choosing a single residue modulo `2b+1` hits each full interval of
radius `b`. One such choice pays at most the average weight.
-/

@[expose] public section

namespace Nat

/-- Every interval of `s` successive integers contains a representative
of each residue modulo `s`. -/
theorem exists_residue_in_window (a : ℕ) {s r : ℕ} (hr : r < s) :
    ∃ k, a ≤ k ∧ k < a + s ∧ k % s = r := by
  have ha := Nat.mod_lt a (show 0 < s by omega)
  rcases le_or_gt (a % s) r with h | h
  · refine ⟨a + (r - a % s), by omega, by omega, ?_⟩
    rw [← Nat.mod_add_mod, Nat.add_sub_of_le h, Nat.mod_eq_of_lt hr]
  · refine ⟨a + (r + s - a % s), by omega, by omega, ?_⟩
    rw [← Nat.mod_add_mod, Nat.add_sub_of_le (by omega), Nat.add_mod_right, Nat.mod_eq_of_lt hr]

end Nat

namespace Finset

/-- For arbitrary real weights some residue class pays at most the
average. A single such class covers every radius-`b` neighborhood
contained in the index set. -/
theorem exists_cover_sum_le (T : Finset ℕ) (w : ℕ → ℝ) (b : ℕ) :
    ∃ S ⊆ T, (∀ j : ℕ, b ≤ j → Icc (j - b) (j + b) ⊆ T →
      ∃ k ∈ S, k ≤ j + b ∧ j ≤ k + b) ∧
      (∑ k ∈ S, w k) ≤ (∑ k ∈ T, w k) / (2 * b + 1) := by
  let s := 2 * b + 1
  let S (r : ℕ) := T.filter fun k ↦ k % s = r
  have hs : 0 < s := Nat.succ_pos _
  obtain ⟨r, hr, hmin⟩ := exists_min_image (range s) (fun r ↦ ∑ k ∈ S r, w k)
    (nonempty_range_iff.mpr hs.ne')
  refine ⟨S r, filter_subset _ _, fun j hj ht ↦ ?_, ?_⟩
  · obtain ⟨k, h₁, h₂, h₃⟩ := Nat.exists_residue_in_window (j - b) (mem_range.mp hr)
    unfold s at h₂
    exact ⟨k, mem_filter.mpr ⟨ht (mem_Icc.mpr ⟨h₁, by omega⟩), h₃⟩, by omega, by omega⟩
  · have hsum : (s : ℝ) * ∑ k ∈ S r, w k ≤ ∑ k ∈ T, w k := by
      rw [← sum_fiberwise_of_maps_to (s := T) (t := range s) (g := fun k ↦ k % s)
        (fun k _ ↦ mem_range.mpr (Nat.mod_lt k hs)) w]
      simpa only [sum_const, card_range, nsmul_eq_mul] using
        sum_le_sum (s := range s) (f := fun _ ↦ ∑ k ∈ S r, w k) hmin
    have hs' : 0 < (s : ℝ) := Nat.cast_pos.mpr hs
    simpa only [s, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using
      (le_div_iff₀' hs').mpr hsum

end Finset
