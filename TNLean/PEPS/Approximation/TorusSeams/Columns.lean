/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusSeams.Symmetries

/-!
# Inserting unused columns

Lay a shorter torus of width `m` inside the original square of side
`n`. In the chart at `c` leave `n - m` columns unused starting at `c`.
The untested sites in a permutation completion need no particular
order. The two sides of the chart are translates of the original.
-/

@[expose] public section

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator

namespace TNLean.PEPS.TorusSeams

open Approximation TorusInformation

variable {m n H b c : ℕ} [NeZero m] [NeZero n] [NeZero H]

/-- Embed the shorter circumference by inserting space at column `c`. -/
def align (hm : m ≤ n) (c : ℕ) : TorusVertex m H ↪ TorusVertex n H where
  toFun i := (↑(if i.1.val < c then i.1.val else n - m + i.1.val), i.2)
  inj' := by
    have hv (i : ZMod m) : (if i.val < c then i.val else n - m + i.val) < n := by
      have := i.val_lt
      split <;> omega
    rintro ⟨i, y⟩ ⟨j, z⟩ h
    have he := congrArg ZMod.val (congrArg Prod.fst h)
    simp only [ZMod.val_natCast_of_lt (hv _)] at he
    have hi : i = j := ZMod.val_injective _ (by split_ifs at he <;> omega)
    have hy : y = z := congrArg Prod.snd h
    exact Prod.ext hi hy

omit [NeZero n] [NeZero H] in
theorem align_val (hm : m ≤ n) (c : ℕ) (i : TorusVertex m H) :
    (align hm c i).1.val = if i.1.val < c then i.1.val else n - m + i.1.val := by
  have := i.1.val_lt
  exact ZMod.val_natCast_of_lt (by split <;> omega)

omit [NeZero n] [NeZero H] in
theorem align_raw (hm : m ≤ n) (i : TorusVertex m H) :
    align hm m i = ((i.1.val : ZMod n), i.2) := by
  simp [align, i.1.val_lt]

/-- Some permutation of all sites carrying the raw chart to the
chart at `c`. Only its values on the raw chart matter. -/
noncomputable def arrange (hm : m ≤ n) (c : ℕ) : Equiv.Perm (TorusVertex n H) :=
  (Equiv.Perm.exists_extending_pair (align (H := H) hm m) (align (H := H) hm c)
    (align (H := H) hm m).injective (align (H := H) hm c).injective).choose

omit [NeZero n] in
theorem arrange_apply (hm : m ≤ n) (c : ℕ) (i : TorusVertex m H) :
    arrange hm c (align hm m i) = align hm c i :=
  (Equiv.Perm.exists_extending_pair (align (H := H) hm m) (align (H := H) hm c)
    (align (H := H) hm m).injective (align (H := H) hm c).injective).choose_spec i

theorem arrange_val (hm : m ≤ n) (c : ℕ) (i : TorusVertex n H) (hi : i.1.val < m) :
    (arrange hm c i).1.val = (if i.1.val < c then i.1.val else n - m + i.1.val) ∧
      (arrange hm c i).2 = i.2 := by
  let j : TorusVertex m H := (↑i.1.val, i.2)
  have hj : j.1.val = i.1.val := ZMod.val_natCast_of_lt hi
  have he : align hm m j = i := by rw [align_raw, hj, ZMod.natCast_zmod_val]
  have ha := arrange_apply hm c j
  rw [he] at ha
  rw [ha, align_val, hj]
  exact ⟨rfl, rfl⟩

end TNLean.PEPS.TorusSeams
