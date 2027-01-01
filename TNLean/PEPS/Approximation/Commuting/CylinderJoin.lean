/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Commuting.ReplicaPlacement
public import Mathlib.Data.ZMod.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-!
# Periodic constraints on cylinders

A column has sites `Y`, with any finite alphabet. Translate a fixed family of
tests on `r` consecutive columns around a circle. Once the period is at least
`2r`, concatenating any number of copies changes each test either by nothing
or by the same cyclic permutation of the first `r` columns of each copy.

The vertical geometry is deliberately left free. On a rectangular torus the
tests will be the vertical translates of one square matrix.
-/

@[expose] public section

open Matrix ManyBody Finset

namespace TNLean.PEPS.CommutingTorus

variable {r n k : ℕ} [NeZero n] [NeZero k] {Y α ι : Type*}

/-- The consecutive offsets at a chosen point on a periodic axis. -/
def arc (hr : r ≤ n) (x : ZMod n) : Fin r ↪ ZMod n where
  toFun a := x + (a.val : ZMod n)
  inj' a b h := by
    apply Fin.ext
    simpa only [ZMod.val_natCast_of_lt (a.isLt.trans_le hr),
      ZMod.val_natCast_of_lt (b.isLt.trans_le hr)]
      using congrArg ZMod.val (add_left_cancel h)

omit [NeZero n] in
theorem arc_apply (hr : r ≤ n) (x : ZMod n) (a : Fin r) :
    arc hr x a = x + (a.val : ZMod n) := rfl

theorem arc_val_of_lt (hr : r ≤ n) (x : ZMod n) (a : Fin r) (h : x.val + a.val < n) :
    (arc hr x a).val = x.val + a.val := by
  rw [arc_apply, ZMod.val_add, ZMod.val_natCast_of_lt (a.isLt.trans_le hr), Nat.mod_eq_of_lt h]

theorem arc_val_of_le (hr : r ≤ n) (x : ZMod n) (a : Fin r) (h : n ≤ x.val + a.val) :
    (arc hr x a).val = x.val + a.val - n := by
  have he := ZMod.val_natCast_of_lt (a.isLt.trans_le hr)
  rw [arc_apply, ZMod.val_add_of_le (by rwa [he]), he]

/-- Concatenation, with the copy index as the high digit. -/
def concatenate (k n : ℕ) [NeZero k] [NeZero n] : Fin k × ZMod n ≃ ZMod (k * n) :=
  (((Equiv.refl (Fin k)).prodCongr (ZMod.finEquiv n).toEquiv.symm).trans
    finProdFinEquiv).trans (ZMod.finEquiv (k * n)).toEquiv

private theorem val_finEq (a : Fin n) : (ZMod.finEquiv n a).val = a.val := by
  cases n with
  | zero => exact Fin.elim0 a
  | succ n => rfl

theorem concatenate_val (i : Fin k) (x : ZMod n) :
    (concatenate k n (i, x)).val = x.val + n * i.val := by
  have hx : ((ZMod.finEquiv n).symm x).val = x.val := by
    rw [← val_finEq, RingEquiv.apply_symm_apply]
  change (ZMod.finEquiv (k * n) (finProdFinEquiv (i, (ZMod.finEquiv n).symm x))).val = _
  rw [val_finEq]
  exact congrArg (· + n * i.val) hx

theorem concatenate_eq (i : Fin k) (x : ZMod n) :
    concatenate k n (i, x) = (x.val : ZMod (k * n)) + n * (i.val : ZMod (k * n)) := by
  rw [← ZMod.natCast_zmod_val (concatenate k n (i, x)), concatenate_val, Nat.cast_add,
    Nat.cast_mul]

omit [NeZero n] in
private theorem copy_step (i : Fin k) :
    (n : ZMod (k * n)) * ((i + 1).val : ZMod (k * n)) =
      n * (i.val : ZMod (k * n)) + n := by
  rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod]
  have hh : (n : ZMod (k * n)) * (k : ZMod (k * n)) = 0 := by
    rw [mul_comm, ← Nat.cast_mul, ZMod.natCast_self]
  have he := congrArg (fun a : ℕ ↦ (n : ZMod (k * n)) * a) (Nat.mod_add_div (i.val + 1) k)
  simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, mul_add, ← mul_assoc,
    hh, zero_mul, add_zero, mul_one] using he

private theorem arc_inside_copy (hr : r ≤ n) (hk : r ≤ k * n) (i : Fin k) (x : ZMod n)
    (a : Fin r) (ha : x.val + a.val < n) :
    concatenate k n (i, arc hr x a) = arc hk (concatenate k n (i, x)) a := by
  rw [concatenate_eq, arc_val_of_lt _ _ _ ha, Nat.cast_add, arc_apply, concatenate_eq]
  abel

private theorem arc_next_copy (hr : r ≤ n) (hk : r ≤ k * n) (i : Fin k) (x : ZMod n)
    (a : Fin r) (ha : n ≤ x.val + a.val) :
    concatenate k n (i + 1, arc hr x a) = arc hk (concatenate k n (i, x)) a := by
  rw [concatenate_eq, arc_val_of_le _ _ _ ha, Nat.cast_sub ha, Nat.cast_add, copy_step,
    arc_apply, concatenate_eq]
  abel

/-- Place a run of whole columns around the cylinder. -/
def columns (hr : r ≤ n) (x : ZMod n) : Fin r × Y ↪ ZMod n × Y :=
  (arc hr x).prodMap (Function.Embedding.refl Y)

omit [NeZero n] in
theorem columns_apply (hr : r ≤ n) (x : ZMod n) (a : Fin r × Y) :
    columns hr x a = (arc hr x a.1, a.2) := rfl

/-- Reassemble a family of cylinders along the periodic direction. -/
def joinSites (k n : ℕ) [NeZero k] [NeZero n] (Y : Type*) :
    Fin k × (ZMod n × Y) ≃ ZMod (k * n) × Y :=
  (Equiv.prodAssoc _ _ _).symm.trans ((concatenate k n).prodCongr (Equiv.refl Y))

theorem joinSites_apply (i : Fin k) (x : ZMod n) (y : Y) :
    joinSites k n Y (i, x, y) = (concatenate k n (i, x), y) := rfl

variable [Fintype Y] [DecidableEq Y] [DecidableEq α]

/-- All horizontal translates of the tests on `r` columns. -/
noncomputable def ringTests (hr : r ≤ n)
    (P : ι → Matrix (Fin r × Y → α) (Fin r × Y → α) ℂ) (z : ZMod n × ι) :
    Matrix (ZMod n × Y → α) (ZMod n × Y → α) ℂ :=
  placeAlong (X := fun _ ↦ α) (columns hr z.1) (P z.2)

/-- The sites moved to the following copy. -/
def firstStrip (n r : ℕ) [NeZero n] (Y : Type*) [Fintype Y] : Finset (ZMod n × Y) :=
  univ.filter fun p ↦ p.1.val < r

omit [DecidableEq Y] in
private theorem firstStrip_mem (x : ZMod n) (y : Y) :
    (x, y) ∈ firstStrip n r Y ↔ x.val < r := by simp [firstStrip]

/-- Advancing by one column carries into the next copy only at the right endpoint. -/
theorem concatenate_add_one (hn : 2 ≤ n) (i : Fin k) (x : ZMod n) :
    concatenate k n (i, x) + 1 =
      concatenate k n (if x.val + 1 < n then i else i + 1, x + 1) := by
  have hk : 2 ≤ k * n := hn.trans (Nat.le_mul_of_pos_left n (NeZero.pos k))
  split
  · simpa [arc_apply] using (arc_inside_copy hn hk i x ⟨1, by omega⟩ (by simp; omega)).symm
  · simpa [arc_apply] using (arc_next_copy hn hk i x ⟨1, by omega⟩ (by simp; omega)).symm

/-- In copy coordinates, each test lies either inside a block or across its right seam. -/
theorem pullback_ring_test (hr : r ≤ n) (hk : r ≤ k * n) (hn : 2 * r ≤ n)
    (P : ι → Matrix (Fin r × Y → α) (Fin r × Y → α) ℂ)
    (i : Fin k) (x : ZMod n) (t : ι) :
    placeAlong (X := fun _ ↦ α) (joinSites k n Y).symm.toEmbedding
        (ringTests hk P (concatenate k n (i, x), t)) =
      if x.val + r ≤ n then
        placeAlong (X := fun _ ↦ α) (copySites i) (ringTests hr P (x, t))
      else
        placeAlong (X := fun _ ↦ α)
          ((copySites i).trans (seamCycle k (firstStrip n r Y)).toEmbedding)
          (ringTests hr P (x, t)) := by
  simp only [ringTests, placeAlong_placeAlong]
  by_cases hx : x.val + r ≤ n
  · rw [ite_eq_left hx]
    congr 1
    ext1 a
    apply (joinSites k n Y).injective
    rw [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.apply_symm_apply]
    exact Prod.ext (arc_inside_copy hr hk i x a.1 (by omega)).symm rfl
  · rw [ite_eq_right hx]
    congr 1
    ext1 a
    apply (joinSites k n Y).injective
    rw [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.apply_symm_apply]
    change (arc hk (concatenate k n (i, x)) a.1, a.2) =
      joinSites k n Y (seamCycle k (firstStrip n r Y) (i, arc hr x a.1, a.2))
    simp only [seamCycle_apply, firstStrip_mem]
    have hxlt := x.val_lt
    by_cases ha : x.val + a.1.val < n
    · rw [ite_eq_right (by rw [arc_val_of_lt _ _ _ ha]; omega)]
      exact Prod.ext (arc_inside_copy hr hk i x a.1 ha).symm rfl
    · rw [ite_eq_left (by rw [arc_val_of_le _ _ _ (le_of_not_gt ha)]; omega)]
      exact Prod.ext (arc_next_copy hr hk i x a.1 (le_of_not_gt ha)).symm rfl

/-- Cutting before column zero and reconnecting creates precisely the periodic
tests of period `k * n`. The strip rotation is independent of the anchor. -/
theorem joined_ringTests (hr : r ≤ n) (hk : r ≤ k * n) (hn : 2 * r ≤ n)
    (P : ι → Matrix (Fin r × Y → α) (Fin r × Y → α) ℂ) :
    Joined (ringTests hr P) (ringTests hk P) (joinSites k n Y) (firstStrip n r Y) := by
  rintro ⟨z, t⟩
  obtain ⟨⟨i, x⟩, rfl⟩ := (concatenate k n).surjective z
  refine ⟨(x, t), i, ?_⟩
  rw [pullback_ring_test hr hk hn]
  split <;> simp

end TNLean.PEPS.CommutingTorus
