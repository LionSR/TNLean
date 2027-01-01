/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Tips.SpatialSum

/-!
# Nested variable radii

At scale `s` use radius `s + z - z/s` at a center of height `z`.
At scale `2s` it grows by `s + z/(2s)`. Save half a mesh
for rounding. The rest pays the depth at each core site.
-/

@[expose] public section

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator

namespace TNLean.PEPS.Approximation.Tips

open AngularGrid

variable {m k : ℕ} {D s : ℝ} {h : SquareLatticeVertex m m → ℝ}
  {U E : Finset (SquareLatticeVertex m m)}

/-- Radius of the core around one center. -/
noncomputable def radius (s z : ℝ) := s + z - z / s

/-- Radius of the surrounding region, before rounding to cells. -/
noncomputable def outer (s z : ℝ) := radius (2 * s) z - 1 / 2 * s

variable {z w : ℝ}

theorem radius_nonneg (hs : 1 ≤ s) (hz : 0 ≤ z) : 0 ≤ radius s z := by
  unfold radius
  linarith [div_le_self hz hs]

theorem radius_le (hs : 1 ≤ s) (hz : 0 ≤ z) : radius s z ≤ s + z :=
  sub_le_self _ (div_nonneg hz (zero_le_one.trans hs))

theorem outer_le (hs : 1 ≤ s) (hz : 0 ≤ z) :
    outer s z + 1 / 2 * s ≤ 2 * s + z := by
  rw [outer, sub_add_cancel]
  exact radius_le (by linarith) hz

theorem depth_pos (hs : 1 ≤ s) (hz : 0 ≤ z) : 0 < depth s z := by
  unfold depth; positivity

theorem outer_covers (hs : 1 ≤ s) (hz : 0 ≤ z) (hw : w ≤ z + radius s z) :
    radius s z + depth s w ≤ outer s z := by
  have hs' : 0 < s := by linarith
  have hd := (div_le_div_of_nonneg_right (hw.trans
    (add_le_add_right (radius_le hs hz) z)) hs'.le)
  have hd' : (z + (s + z)) / s = 1 + 2 * (z / s) := by field_simp; ring
  have hh : z / (2 * s) = z / s / 2 := by field_simp
  unfold depth outer radius
  rw [hd'] at hd
  rw [hh]
  linarith [div_nonneg hz hs'.le]

theorem radius_le_outer (hs : 1 ≤ s) (hz : 0 ≤ z) : radius s z ≤ outer s z :=
  (le_add_of_nonneg_right (depth_pos hs hz).le).trans
    (outer_covers hs hz (le_add_of_nonneg_right (radius_nonneg hs hz)))

/-- The height of the center controls the cost of every point in its core. -/
theorem Profile.depth_le (g : Profile h k D) (hs : 1 ≤ s)
    {x y : SquareLatticeVertex m m} (hd : gap x y ≤ Tips.radius s (h y)) :
    gap x y + depth s (h x) ≤ outer s (h y) :=
  (add_le_add_left hd _).trans (outer_covers hs (g.nonneg y)
    ((g.lip x y).trans (add_le_add_right hd _)))

theorem separated_radii (hs : 2 ≤ s) (hz : s ≤ z) (hw : 0 ≤ w) :
    radius (2 * s) z + 1 / 2 * s + radius (2 * s) w ≤ 8 * max z w := by
  have hs' : 1 ≤ s := by linarith
  linarith [radius_le (show 1 ≤ 2 * s by linarith) (show 0 ≤ z by linarith),
    radius_le (show 1 ≤ 2 * s by linarith) hw,
    le_max_left z w, le_max_right z w]

end TNLean.PEPS.Approximation.Tips
