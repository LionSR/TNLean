/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusSeams.Cost

/-!
# A movable cut outside a prescribed arc

A cyclic strip of width at most `m - 8*b` admits a gap with the
required shoulders. Read starting at any column, including when
the strip crosses the origin. The two charts then differ by a
single translation over the entire strip.
-/

@[expose] public section

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator

namespace TNLean.PEPS.TorusSeams

open Approximation TorusInformation

variable {m n H b c : ℕ} [NeZero m] [NeZero n] [NeZero H]

variable {a w d : ℕ}

omit [NeZero m] in
/-- Choose the second gap after a nonwrapping arc near zero and
before it otherwise. The last inequality allows wrapping. -/
theorem choose_cut (ha : a < m) (hw : w + 8 * b ≤ m) :
    ∃ c : ℕ, 2 * b ≤ c ∧ c + 3 * b ≤ m ∧ (a + w ≤ c ∨ c + b ≤ a ∧ a + w ≤ m + c) := by
  by_cases h : a < 3 * b
  · exact ⟨max (2 * b) (a + w), by omega, by omega, Or.inl (by omega)⟩
  · exact ⟨max (2 * b) (a + w - m), by omega, by omega, Or.inr (by omega)⟩

omit [NeZero H] in
theorem arc_align (hm : m ≤ n) (hw : w + 8 * b ≤ m) (hc : c + 3 * b ≤ m)
    {x : ZMod m} (h : x.val + w ≤ c ∨ c + b ≤ x.val ∧ x.val + w ≤ m + c)
    {i : TorusVertex m H} (hi : i.1 = x + ↑d) (hd : d < w) :
    (i.1.val < c ∨ c + b ≤ i.1.val) ∧
      (align hm c i).1 = (align hm c (x, (0 : ZMod H))).1 + ↑d := by
  have hx := x.val_lt
  have he : i.1.val = if x.val + d < m then x.val + d else x.val + d - m := by
    rw [hi, val_add_offset]
    split
    · exact Nat.mod_eq_of_lt (by omega)
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  refine ⟨by split_ifs at he <;> omega, ZMod.val_injective _ ?_⟩
  rw [align_val, val_add_offset, align_val]
  change (if i.1.val < c then i.1.val else n - m + i.1.val) =
    ((if x.val < c then x.val else n - m + x.val) + d) % n
  by_cases hd' : x.val + d < m
  · rw [ite_eq_left hd'] at he
    rw [Nat.mod_eq_of_lt (by split <;> omega)]
    split_ifs <;> omega
  · rw [ite_eq_right hd'] at he
    rw [ite_eq_right (by omega : ¬x.val < c), ite_eq_left (by omega : i.1.val < c),
      Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

end TNLean.PEPS.TorusSeams
