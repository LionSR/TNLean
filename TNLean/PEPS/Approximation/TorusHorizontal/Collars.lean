/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusHorizontal.Frames

/-!
# Profiles on a cyclic interval

Membership in a tapered region is expressed relative to its central
cut. Negative offsets appear at the high end of the circle.
-/

@[expose] public section

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator

namespace TNLean.PEPS.TorusHorizontal

open Approximation TorusInformation TorusSeams Function

variable {m n b h H k q R : ℕ} [NeZero m] [NeZero n]

variable {I : Type} (σ : Cells m h I) (Y : Rows n h)

variable {a x : ZMod m} {p l s : ℕ}

theorem in_profile (hm : 4 * h ≤ m) :
    ((x - (a - ↑(2 * h))).val < 4 * h ∧ Profile h l s (x - (a - ↑(2 * h))).val) ↔
      (x - a).val < depth h l s ∨ m ≤ (x - a).val + depth h l s := by
  rw [sub_sub_eq_add_sub, add_sub_right_comm, val_add_offset]
  have := (x - a).val_lt
  have hd : depth h l s ≤ h := min_le_left _ _
  unfold Profile
  by_cases h₁ : (x - a).val + 2 * h < m
  · rw [Nat.mod_eq_of_lt h₁]
    omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

variable {σ Y} {i : I} {z : TorusVertex m n} {c : Bool}

theorem gap_at_cut :
    z ∈ gap h (slab σ Y (c, i)) ↔
      let r := depth h (σ.len i) (z.1 - σ.start i).val
      (z.1 - σ.start i).val < σ.len i ∧
        ((z.2 - Y.line c).val < r ∨ n ≤ (z.2 - Y.line c).val + r) := by
  rw [mem_gap, Box.mem_sites, and_assoc]
  exact and_congr Iff.rfl (in_profile Y.fits)

theorem wedge_at_mid :
    z ∈ wedge h (shield σ Y i) ↔
      let r := depth h (Y.len - 2 * h) ((z.2 - Y.start).val - h)
      (h ≤ (z.2 - Y.start).val ∧ (z.2 - Y.start).val + h < Y.len) ∧
        ((z.1 - σ.mid i).val < r ∨ m ≤ (z.1 - σ.mid i).val + r) := by
  have hm : 4 * h ≤ m := by have := σ.lower i; have := σ.fits i; omega
  rw [mem_wedge, mem_shield, and_assoc, and_left_comm]
  refine and_congr_right fun hy ↦ ?_
  change _ ∧ Profile h _ (z.2 - (Y.start + ↑h)).val _ ↔ _
  rw [advance hy.1]
  exact in_profile hm

theorem gap_start (hx : (z.1 - σ.start i).val < σ.len i)
    (hy : (z.2 - Y.start).val < depth h (σ.len i) (z.1 - σ.start i).val) :
    z ∈ gap h (slab σ Y (false, i)) :=
  gap_at_cut.mpr ⟨hx, Or.inl hy⟩

theorem gap_end (hx : (z.1 - σ.start i).val < σ.len i)
    (hy : (z.2 - Y.start).val < Y.len)
    (hd : Y.len ≤ (z.2 - Y.start).val + depth h (σ.len i) (z.1 - σ.start i).val) :
    z ∈ gap h (slab σ Y (true, i)) := by
  refine gap_at_cut.mpr ⟨hx, Or.inr ?_⟩
  change n ≤ (z.2 - (Y.start + ↑Y.len)).val + _
  rw [passed hy ((Nat.le_add_right _ _).trans Y.upper)]
  omega

end TNLean.PEPS.TorusHorizontal
