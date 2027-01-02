/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusInformation.Bandwidth

/-!
# A tested interval becomes an initial segment

Rotate before ordering the cycle. A site inside the interval
has at least its original clearance to the complement in the
new coordinates. This works even when the interval wraps.
-/

@[expose] public section

namespace TNLean.PEPS.TorusInformation

variable {n : ℕ} [NeZero n]

variable {w : ℕ} {a x y : ZMod n}

/-- Linear order centered on the cyclic interval starting at `a`
and containing `w` sites. -/
noncomputable def centered (a : ZMod n) (w : ℕ) : ZMod n ≃ Fin n :=
  axis (a + ↑(w / 2))

private theorem positions (hw : w ≤ n) (a x : ZMod n) :
    ((centered a w x).val < w ↔ (x - a).val < w) ∧
    min ((x - a).val + 1) (w - (x - a).val) ≤ w - (centered a w x).val := by
  have hn := NeZero.pos n
  have hmid := ZMod.val_natCast_of_lt (show w / 2 < n by omega)
  have ht := (x - a).val_lt
  rw [centered, axis_val, ← sub_sub]
  rcases le_or_gt ((↑(w / 2) : ZMod n).val) (x - a).val with hl | hl
  · rw [ZMod.val_sub hl]
    omega
  · have hne : (↑(w / 2) : ZMod n) - (x - a) ≠ 0 :=
      sub_ne_zero.mpr (fun e ↦ hl.ne (congrArg ZMod.val e.symm))
    rw [← neg_sub (↑(w / 2) : ZMod n) (x - a), ZMod.neg_val,
      ite_eq_right hne, ZMod.val_sub hl.le]
    omega

/-- The interval becomes exactly a prefix of the new order. -/
theorem centered_lt (hw : w ≤ n) (a x : ZMod n) :
    (centered a w x).val < w ↔ (x - a).val < w := (positions hw a x).1

private theorem to_offset (a x : ZMod n) {j : ℕ} (hj : j < n) :
    arcGap x (a + j) = min (Nat.dist (x - a).val j) (n - Nat.dist (x - a).val j) := by
  rw [← arcGap_sub _ _ a, add_sub_cancel_left, arcGap_eq, ZMod.val_natCast_of_lt hj]

/-- Every exterior point in the new coordinates has an exterior
witness in the original cycle at no greater distance. -/
theorem exterior_witness (hx : (x - a).val < w) (hy : ¬(y - a).val < w) :
    ∃ z : ZMod n, ¬(z - a).val < w ∧
      arcGap x z ≤ Nat.dist (centered a w x).val (centered a w y).val := by
  have hw : w < n := (le_of_not_gt hy).trans_lt (y - a).val_lt
  have hgap := (positions hw.le a x).2
  have h₁ := (centered_lt hw.le a x).mpr hx
  have h₂ := mt (centered_lt hw.le a y).mp hy
  rcases le_total ((x - a).val + 1) (w - (x - a).val) with hl | hr
  · have h : n - 1 < n := by omega
    refine ⟨a + ↑(n - 1 : ℕ), ?_, ?_⟩
    · rw [add_sub_cancel_left, ZMod.val_natCast_of_lt h]
      omega
    · rw [to_offset _ _ h]
      unfold Nat.dist
      omega
  · refine ⟨a + w, ?_, ?_⟩
    · rw [add_sub_cancel_left, ZMod.val_natCast_of_lt hw]
      omega
    · rw [to_offset _ _ hw]
      unfold Nat.dist
      omega

end TNLean.PEPS.TorusInformation
