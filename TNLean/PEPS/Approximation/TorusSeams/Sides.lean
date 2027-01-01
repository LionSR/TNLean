/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusSeams.Columns

/-!
# The two translations on either side of an insertion

On the low columns the chart is the identity. On the high columns
it shifts by the inserted width. A change between two charts fixes
an entire neighborhood of the join.
-/

@[expose] public section

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator

namespace TNLean.PEPS.TorusSeams

open Approximation TorusInformation

variable {m n H b c : ℕ} [NeZero m] [NeZero n] [NeZero H]

omit [NeZero n] [NeZero H] in
/-- Translation of the high columns when placing a short circle in
a longer one. -/
def shift (m n : ℕ) : TorusVertex n H := (↑(n - m), 0)

theorem low (hm : m ≤ n) (hc : c ≤ m) {i : TorusVertex n H} (hi : i.1.val < c) :
    arrange hm c i = i := by
  obtain ⟨h, h'⟩ := arrange_val hm c i (hi.trans_le hc)
  rw [ite_eq_left hi] at h
  exact Prod.ext (ZMod.val_injective _ h) h'

omit [NeZero H] in
theorem subtract_shift (hm : m ≤ n) (i : TorusVertex n H) (hi : n - m ≤ i.1.val) :
    (i - shift m n).1.val = i.1.val - (n - m) := by
  have hs : (shift (H := H) m n).1.val = n - m :=
    ZMod.val_natCast_of_lt (by have := NeZero.pos m; omega)
  change (i.1 - (shift (H := H) m n).1).val = _
  rw [ZMod.val_sub (hs.trans_le hi), hs]

theorem high (hm : m ≤ n) {i : TorusVertex n H} (hi : n - m + c ≤ i.1.val) :
    arrange hm c (i - shift m n) = i := by
  have h := subtract_shift hm i (by omega)
  have hv := i.1.val_lt
  obtain ⟨h₁, h₂⟩ := arrange_val hm c (i - shift m n) (by omega)
  rw [h, ite_eq_right (by omega)] at h₁
  exact Prod.ext (ZMod.val_injective _ (h₁.trans (by omega))) (h₂.trans (by simp [shift]))

/-- The permutation from the fixed chart to the chart chosen for a test. -/
noncomputable def transition (hm : m ≤ n) (b c : ℕ) : Equiv.Perm (TorusVertex n H) :=
  arrange hm c * (arrange hm (2 * b))⁻¹

omit [NeZero n] in
theorem transition_apply (hm : m ≤ n) (b c : ℕ) (i : TorusVertex m H) :
    transition hm b c (align hm (2 * b) i) = align hm c i := by
  rw [transition, Equiv.Perm.mul_apply, ← arrange_apply hm (2 * b),
    Equiv.Perm.inv_def, Equiv.symm_apply_apply,
    arrange_apply]

theorem transition_fixed (hm : m ≤ n) (hc : 2 * b ≤ c) (hc' : c + 2 * b ≤ m)
    {i : TorusVertex n H} (hi : i.1.val < 2 * b ∨ n - 2 * b ≤ i.1.val) :
    transition hm b c i = i := by
  rw [transition, Equiv.Perm.mul_apply]
  rcases hi with h | h
  · have he : (arrange hm (2 * b))⁻¹ i = i :=
      ((arrange (H := H) hm (2 * b)).symm_apply_eq.mpr (low hm (by omega) h).symm)
    rw [he]
    exact low hm (by omega) (by omega)
  · have he : (arrange hm (2 * b))⁻¹ i = i - shift m n :=
      ((arrange (H := H) hm (2 * b)).symm_apply_eq.mpr (high hm (by omega)).symm)
    rw [he]
    exact high hm (by omega)

end TNLean.PEPS.TorusSeams
