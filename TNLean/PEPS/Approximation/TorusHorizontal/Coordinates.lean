/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusHorizontal.Offsets

/-!
# Moving the starting point of a cyclic interval

We use natural offsets from the left end of a cell. The three
formulas below distinguish shifts past the chosen site.
-/

@[expose] public section

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator

namespace TNLean.PEPS.TorusHorizontal

open Approximation TorusInformation TorusSeams Function

variable {m n b h H k q R : ℕ} [NeZero m] [NeZero n]

variable {x a : ZMod m} {r : ℕ}

theorem retreat (h : (x - a).val + r < m) :
    (x - (a - ↑r)).val = (x - a).val + r := by
  rw [sub_sub_eq_add_sub, add_sub_right_comm, val_add_offset, Nat.mod_eq_of_lt h]

theorem advance (h : r ≤ (x - a).val) :
    (x - (a + ↑r)).val = (x - a).val - r := by
  have hr : r < m := h.trans_lt (x - a).val_lt
  have he := ZMod.val_natCast_of_lt hr
  rw [← sub_sub, ZMod.val_sub (he.le.trans h), he]

theorem passed (h : (x - a).val < r) (hr : r ≤ m) :
    (x - (a + ↑r)).val = m + (x - a).val - r := by
  have h₁ : (x - a).val + (m - r) < m := by omega
  have h₂ : (a + ↑r) = a - (↑(m - r) : ZMod m) := by
    rw [Nat.cast_sub hr, ZMod.natCast_self, zero_sub, sub_neg_eq_add]
  rw [h₂, retreat h₁]
  omega

theorem advance_iff (hr : r ≤ m) {l : ℕ} (hl : r + l ≤ m) :
    (x - (a + ↑r)).val < l ↔ r ≤ (x - a).val ∧ (x - a).val < r + l := by
  rcases lt_or_ge (x - a).val r with h | h
  · rw [passed h hr]
    omega
  · rw [advance h]
    omega

end TNLean.PEPS.TorusHorizontal
