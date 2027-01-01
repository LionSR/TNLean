/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusExtension.Joined

/-!
# Coordinates on a longer circle

Write a column as a copy label and an offset inside the copy.
An arc of length at most one block crosses at most one join, even
when it passes the origin of the entire longer circle.
-/

@[expose] public section

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator

namespace TNLean.PEPS.TorusExtension

open Approximation TorusInformation TorusSeams Function

variable {k n H b c q w d : ℕ} [NeZero k] [NeZero n] [NeZero H]

/-- Block number and within-block column, with no coprimality
condition on the two lengths. -/
def block (k n : ℕ) [NeZero k] [NeZero n] : ZMod (k * n) ≃ ZMod k × ZMod n where
  toFun x := (↑(x.val / n), ↑x.val)
  invFun p := ↑(n * p.1.val + p.2.val)
  left_inv x := by
    have h : x.val / n < k := (Nat.div_lt_iff_lt_mul (NeZero.pos n)).mpr x.val_lt
    dsimp only
    rw [ZMod.val_natCast_of_lt h, ZMod.val_natCast, Nat.div_add_mod, ZMod.natCast_zmod_val]
  right_inv p := by
    have h : n * p.1.val + p.2.val < k * n :=
      calc n * p.1.val + p.2.val < n * p.1.val + n := Nat.add_lt_add_left p.2.val_lt _
           _ = (p.1.val + 1) * n := by ring
           _ ≤ k * n := Nat.mul_le_mul_right n p.1.val_lt
    dsimp only
    rw [ZMod.val_natCast_of_lt h, Nat.mul_add_div (NeZero.pos n), Nat.div_eq_of_lt p.2.val_lt,
      Nat.add_zero, ZMod.natCast_zmod_val, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self,
      zero_mul, zero_add, ZMod.natCast_zmod_val]

omit [NeZero n] in
theorem block_start (i : ZMod k) :
    (↑(n * (i + 1).val) : ZMod (k * n)) = ↑(n * i.val) + ↑n := by
  have h := val_add_offset i 1
  rw [Nat.cast_one] at h
  rw [h, ← Nat.cast_add, ← Nat.mul_succ]
  by_cases hi : i.val + 1 < k
  · rw [Nat.mod_eq_of_lt hi]
  · have he : i.val + 1 = k := by have := i.val_lt; omega
    rw [Nat.succ_eq_add_one, he, Nat.mod_self, Nat.mul_zero, Nat.cast_zero, Nat.mul_comm,
      ZMod.natCast_self]

theorem block_offset (x : ZMod (k * n)) (hd : d < n) :
    let p := block k n x
    block k n (x + ↑d) = (if p.2.val + d < n then p.1 else p.1 + 1, p.2 + ↑d) := by
  intro p
  have hx : x = ↑(n * p.1.val + p.2.val) := ((block k n).symm_apply_apply x).symm
  apply (block k n).symm.injective
  rw [Equiv.symm_apply_apply]
  change x + ↑d = ↑(n * (if p.2.val + d < n then p.1 else p.1 + 1).val + (p.2 + ↑d).val)
  rw [hx, val_add_offset, Nat.cast_add, Nat.cast_add]
  split
  · rw [Nat.mod_eq_of_lt (by omega), Nat.cast_add, add_assoc]
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by have := p.2.val_lt; omega),
      block_start, add_assoc, add_assoc, ← Nat.cast_add, ← Nat.cast_add n (p.2.val + d - n),
      Nat.add_sub_of_le (by omega)]

/-- Split the column while retaining its row. -/
def splitBlocks (k n H : ℕ) [NeZero k] [NeZero n] :
    TorusVertex (k * n) H ≃ ZMod k × TorusVertex n H :=
  ((block k n).prodCongr (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _)

end TNLean.PEPS.TorusExtension
