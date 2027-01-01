/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusSwap.CutDistance

/-!
# The two bands around horizontal seams

The same estimates apply on a rectangle with either aspect ratio.
They allow wraparound, and the enlarged region can be empty.
-/

@[expose] public section

open Matrix ManyBody
open scoped InnerProductSpace Matrix.Norms.L2Operator

namespace TNLean.PEPS.TorusSwap

open Approximation.Periodic (Ket Density)
open TorusPreparation TorusExtension TorusCover TorusSeams TorusHorizontal
open Function ManyBody.GlobalMarkov TorusInformation TorusSweep

variable {m n h q b d k t : ℕ} [NeZero m] [NeZero n]

variable {Y : Rows n h} {x y : TorusVertex m n} {r w : ℕ}

/-- Retain both sides of the swap, excluding a closed neighborhood of the cuts. -/
def away (m : ℕ) [NeZero m] (Y : Rows n h) (r : ℕ) : Finset (TorusVertex m n) :=
  Finset.univ.filter fun x ↦ r < depth Y.start Y.len x.2

theorem mem_away : x ∈ away m Y r ↔ r < depth Y.start Y.len x.2 := by
  simp [away]

theorem away_mono (Y : Rows n h) (m : ℕ) [NeZero m] (hr : r ≤ w) :
    away m Y w ⊆ away m Y r :=
  fun _ hx ↦ mem_away.mpr (hr.trans_lt (mem_away.mp hx))

theorem away_collars (Y : Rows n h) (m : ℕ) [NeZero m] (c : Bool) :
    Disjoint (collar m Y c) (away m Y (2 * h)) := by
  refine Finset.disjoint_left.mpr fun p hp he ↦ ?_
  have hs : 2 * h < arcGap p.2 (Y.line c) := by
    have hi := mem_away.mp he
    rw [depth, lt_min_iff] at hi
    cases c
    · exact hi.1
    · exact hi.2
  rw [← arcGap_sub _ _ (Y.line c), sub_self, arcGap_eq, ZMod.val_zero,
    Nat.dist_zero_right, lt_min_iff] at hs
  have ht := (Finset.mem_filter.mp hp).2
  rw [retreat (by omega)] at ht
  omega

/-- Anchors with an effect reaching far enough away from the seam
to be routed wholly to one slot. -/
theorem away_box (hr : 2 * h + r + 1 ≤ depth Y.start Y.len x.2)
    (hy : y ∈ torusBox id x r) : y ∈ away m Y (2 * h) := by
  have hd := rows_slow Y x y
  dsimp only at hd
  rw [boxGap_comm] at hd
  have hb := boxGap_le_iff.mpr hy
  rw [mem_away]
  omega

theorem box_side (hl : Y.len < n) (hr : r < depth Y.start Y.len x.2) :
    torusBox id x r ⊆ rows m Y ∨ Disjoint (torusBox id x r) (rows m Y) := by
  have ha : ∀ y ∈ torusBox id x r, y ∈ rows m Y ↔ x ∈ rows m Y := by
    intro y hy
    rw [mem_rows, mem_rows]
    exact same_side hl hr ((le_max_right _ _).trans (boxGap_le_iff.mpr hy))
  by_cases hx : x ∈ rows m Y
  · exact Or.inl fun y hy ↦ (ha y hy).mpr hx
  exact Or.inr (Finset.disjoint_left.mpr fun y hy hz ↦ hx ((ha y hy).mp hz))

theorem near_box (hr : depth Y.start Y.len x.2 < 2 * h + r + 1 + w)
    (hy : y ∈ torusBox id x r) : y ∈ (away m Y (2 * h + 2 * r + w))ᶜ := by
  have hd := rows_slow Y y x
  dsimp only at hd
  have hb := boxGap_le_iff.mpr hy
  rw [Finset.mem_compl, mem_away]
  omega

end TNLean.PEPS.TorusSwap
