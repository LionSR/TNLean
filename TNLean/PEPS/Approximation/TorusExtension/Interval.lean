/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusExtension.Blocks

/-!
# Reading a long strip from one copy

When the tested arc wraps, the last columns of one block and the
first columns of the next need to come from the same input. The
carry in the block number cancels the change of copy label.
-/

@[expose] public section

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator

namespace TNLean.PEPS.TorusExtension

open Approximation TorusInformation TorusSeams Function

variable {k n H b c q w d : ℕ} [NeZero k] [NeZero n] [NeZero H]

theorem block_interval (x : ZMod (k * n)) (hw : w + 8 * b ≤ n) :
    ∃ c : ℕ, 2 * b ≤ c ∧ c + 3 * b ≤ n ∧ ∃ j : ZMod k, ∀ d < w,
      let p := block k n (x + ↑d)
      (p.2.val < c ∨ c + b ≤ p.2.val) ∧
      (if c ≤ p.2.val then p.1 + 1 else p.1) = j ∧ p.2 = (block k n x).2 + ↑d := by
  let y := block k n x
  obtain ⟨c, hc, hc', h⟩ := choose_cut y.2.val_lt hw
  refine ⟨c, hc, hc', if y.2.val + w ≤ c then y.1 else y.1 + 1, ?_⟩
  intro d hd
  have hv := y.2.val_lt
  have he : (y.2 + ↑d).val =
      if y.2.val + d < n then y.2.val + d else y.2.val + d - n := by
    rw [val_add_offset]
    split
    · exact Nat.mod_eq_of_lt (by omega)
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [block_offset x (by omega : d < n)]
  change ((y.2 + ↑d).val < c ∨ c + b ≤ (y.2 + ↑d).val) ∧
    (if c ≤ (y.2 + ↑d).val then (if y.2.val + d < n then y.1 else y.1 + 1) + 1
      else if y.2.val + d < n then y.1 else y.1 + 1) = _ ∧ _
  rw [he]
  refine ⟨?_, ?_, rfl⟩ <;> split_ifs <;> first | rfl | omega

theorem single_copy (x : ZMod (k * n)) (hw : w + 8 * b ≤ n) :
    ∃ c : ℕ, 2 * b ≤ c ∧ c + 3 * b ≤ n ∧ ∃ j : ZMod k, ∀ (z : TorusVertex (k * n) H),
      ∀ d < w, z.1 = x + ↑d →
        let u := splitBlocks k n H z
        (u.2.1.val < c ∨ c + b ≤ u.2.1.val) ∧
        joinAt (Equiv.addRight 1) n H c u = (j, (block k n x).2 + ↑d, z.2) := by
  obtain ⟨c, hc, hc', j, h⟩ := block_interval x hw
  refine ⟨c, hc, hc', j, ?_⟩
  intro z d hd hz u
  obtain ⟨h₁, h₂, h₃⟩ := h d hd
  rw [joinAt_apply]
  have he : u = ((block k n (x + ↑d)).1, (block k n (x + ↑d)).2, z.2) := by
    rw [← hz]
    rfl
  rw [he]
  exact ⟨h₁, Prod.ext h₂ (Prod.ext h₃ rfl)⟩

end TNLean.PEPS.TorusExtension
