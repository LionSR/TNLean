/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Algebra.GroupWithZero.Nat
public import Mathlib.Tactic.ToDual
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Tactic.Finiteness.Attr
import Mathlib.Tactic.SetLike

/-!
# Neighbours on a cycle

A site of a cycle of at least two sites differs from both of its neighbours, and a site of a
cycle of at least three sites differs from its second neighbour.
-/

@[expose] public section

namespace Fin

variable {N : ℕ} [NeZero N]

/-- One step on a cycle of at least two sites is nontrivial. -/
theorem one_ne_zero_of_two_le (hN : 2 ≤ N) : (1 : Fin N) ≠ 0 := by
  rw [Ne, Fin.one_eq_zero_iff]
  omega

/-- On a cycle of at least two sites the next site is a different one. -/
theorem add_one_ne_self (hN : 2 ≤ N) (i : Fin N) : i + 1 ≠ i :=
  fun h ↦ one_ne_zero_of_two_le hN (add_eq_left.mp h)

/-- On a cycle of at least two sites the previous site is a different one. -/
theorem sub_one_ne_self (hN : 2 ≤ N) (i : Fin N) : i - 1 ≠ i :=
  fun h ↦ one_ne_zero_of_two_le hN (sub_eq_self.mp h)

/-- On a cycle of at least three sites the second neighbour is a different site. -/
theorem add_one_add_one_ne_self (hN : 3 ≤ N) (i : Fin N) : i + 1 + 1 ≠ i := by
  intro h
  rw [add_assoc] at h
  have h1 := congrArg Fin.val (add_eq_left.mp h)
  rw [Fin.val_add, Fin.val_one', Fin.val_zero, Nat.mod_eq_of_lt (by omega : 1 < N),
    Nat.mod_eq_of_lt (by omega : 1 + 1 < N)] at h1
  omega

end Fin
