/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusConstraints.Schedule
public import TNLean.PEPS.Approximation.TorusPreparation.Horizontal

/-!
# Distance from two periodic cuts

The minimum of the two cyclic distances gives a coordinate
that changes by at most the displacement of a local term.
An interval test is constant throughout a ball of smaller radius.
-/

@[expose] public section

open Matrix ManyBody
open scoped InnerProductSpace Matrix.Norms.L2Operator

namespace TNLean.PEPS.TorusSwap

open Approximation.Periodic (Ket Density)
open TorusPreparation TorusExtension TorusCover TorusSeams TorusHorizontal
open Function ManyBody.GlobalMarkov TorusInformation TorusSweep

variable {m n h q b d k t : ℕ} [NeZero m] [NeZero n]

variable {a x y : ZMod n} {l r : ℕ}

/-- Distance to the nearer endpoint of the cyclic interval. -/
def depth (a : ZMod n) (l : ℕ) (x : ZMod n) :=
  min (arcGap x a) (arcGap x (a + ↑l))

omit [NeZero n] in
theorem arc_triangle (x y a : ZMod n) :
    arcGap x a ≤ arcGap y a + arcGap x y := by
  have h₁ : IsNear (arcGap y a) (y - a) := le_rfl
  have h₂ : IsNear (arcGap x y) (x - y) := le_rfl
  have he := h₁.add h₂
  rw [add_comm (y - a), sub_add_sub_cancel] at he
  exact he

omit [NeZero n] in
theorem depth_le (a x y : ZMod n) (l : ℕ) :
    depth a l x ≤ depth a l y + arcGap x y := by
  unfold depth
  rw [← min_add_add_right]
  exact min_le_min (arc_triangle _ _ _) (arc_triangle _ _ _)

theorem clear_iff (hl : l < n) :
    r < depth a l x ↔
      (r < (x - a).val ∧ (x - a).val + r < l) ∨
      (l + r < (x - a).val ∧ (x - a).val + r < n) := by
  rw [depth, ← arcGap_sub x a a, sub_self, ← arcGap_sub x (a + ↑l) a,
    add_sub_cancel_left, arcGap_eq, arcGap_eq, ZMod.val_zero, ZMod.val_natCast_of_lt hl]
  have := (x - a).val_lt
  unfold Nat.dist
  omega

theorem same_side (hl : l < n) (hx : r < depth a l x) (hy : arcGap y x ≤ r) :
    (y - a).val < l ↔ (x - a).val < l := by
  rw [clear_iff hl] at hx
  rw [← arcGap_sub y x a, arcGap_eq] at hy
  have h₁ := (x - a).val_lt
  have h₂ := (y - a).val_lt
  unfold Nat.dist at hy
  omega

omit [NeZero m] [NeZero n] in
theorem rows_slow (Y : Rows n h) :
    TorusConstraints.Slow (fun x : TorusVertex m n ↦ depth Y.start Y.len x.2) := by
  intro x y
  exact (depth_le _ _ _ _).trans (Nat.add_le_add_left (le_max_right _ _) _)

end TNLean.PEPS.TorusSwap
