/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusInformation.Interval
public import TNLean.PEPS.Approximation.Tips.NearPairs
public import QICLean.ManyBody.Sites.Lattice.TorusBox
import TNLean.PEPS.Approximation.Information.AngularInformationGeometry

/-!
# Rectangles on the torus

The chosen permutation opens both cycles. It sends a given rectangle
to a corner of the square. A point inside sees no closer exterior
site after this change of coordinates.
-/

@[expose] public section

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator

namespace TNLean.PEPS.TorusInformation

open Approximation

variable {m n : ℕ}

/-- Sup distance on a discrete torus. -/
def boxGap (x y : TorusVertex m n) : ℕ := max (arcGap x.1 y.1) (arcGap x.2 y.2)

theorem boxGap_comm (x y : TorusVertex m n) : boxGap x y = boxGap y x := by
  rw [boxGap, boxGap, arcGap_comm x.1, arcGap_comm x.2]

@[simp] theorem boxGap_self (x : TorusVertex m n) : boxGap x x = 0 := by simp [boxGap]

/-- A product of two consecutive cyclic intervals, including full circles. -/
structure Box (m n : ℕ) where
  start : TorusVertex m n
  width : ℕ
  height : ℕ
  width_le : width ≤ m
  height_le : height ≤ n

variable [NeZero m] [NeZero n]

theorem boxGap_le_iff {x y : TorusVertex m n} {r : ℕ} :
    boxGap x y ≤ r ↔ x ∈ torusBox id y r := by
  rw [mem_torusBox, boxGap, max_le_iff]
  rfl

/-- The sites lying in the rectangle. -/
def Box.sites (V : Box m n) : Finset (TorusVertex m n) :=
  Finset.univ.filter fun x ↦
    (x.1 - V.start.1).val < V.width ∧ (x.2 - V.start.2).val < V.height

@[simp] theorem Box.mem_sites {V : Box m n} {x : TorusVertex m n} :
    x ∈ V.sites ↔ (x.1 - V.start.1).val < V.width ∧ (x.2 - V.start.2).val < V.height := by
  simp [sites]

/-- The opening permutation centered in the rectangle. -/
noncomputable def Box.order (V : Box m n) : TorusVertex m n ≃ SquareLatticeVertex m n :=
  (centered V.start.1 V.width).prodCongr (centered V.start.2 V.height)

theorem Box.prefix (V : Box m n) (x : TorusVertex m n) :
    x ∈ V.sites ↔ (V.order x).1.val < V.width ∧ (V.order x).2.val < V.height := by
  rw [mem_sites]
  exact and_congr (centered_lt V.width_le _ _).symm (centered_lt V.height_le _ _).symm

omit [NeZero n] in
/-- Physical sup distance in terms of the two finite coordinates. -/
theorem physical (x y : SquareLatticeVertex n n) :
    Tips.gap x y = ↑(max (Nat.dist x.1.val y.1.val) (Nat.dist x.2.val y.2.val)) := by
  rw [Tips.gap, dist_sitePosition_eq_supDist]
  congr 1
  simp only [supDist, rectangleEmbedding, Nat.dist]
  omega

theorem Box.dist (V : Box n n) (x y : TorusVertex n n) :
    Tips.gap (V.order x) (V.order y) ≤ 2 * (boxGap x y : ℝ) := by
  rw [physical]
  norm_cast
  have hx : Nat.dist (V.order x).1.val (V.order y).1.val ≤ 2 * arcGap x.1 y.1 :=
    axis_dist _ _ _
  have hy : Nat.dist (V.order x).2.val (V.order y).2.val ≤ 2 * arcGap x.2 y.2 :=
    axis_dist _ _ _
  unfold boxGap
  omega

/-- A physical site across the opened boundary can always be
replaced by an exterior site at least as close in the torus metric. -/
theorem Box.exterior {V : Box n n} {x y : TorusVertex n n}
    (hx : x ∈ V.sites) (hy : y ∉ V.sites) :
    ∃ z ∉ V.sites, (boxGap x z : ℝ) ≤ Tips.gap (V.order x) (V.order y) := by
  obtain ⟨hx, hx'⟩ := mem_sites.mp hx
  rw [mem_sites, not_and_or] at hy
  rw [physical]
  rcases hy with hy | hy
  · obtain ⟨z, hz, hd⟩ := exterior_witness hx hy
    refine ⟨(z, x.2), fun h ↦ hz (mem_sites.mp h).1, ?_⟩
    rw [boxGap, arcGap_self, max_eq_left (Nat.zero_le _)]
    exact Nat.cast_le.mpr (hd.trans (le_max_left _ _))
  · obtain ⟨z, hz, hd⟩ := exterior_witness hx' hy
    refine ⟨(x.1, z), fun h ↦ hz (mem_sites.mp h).2, ?_⟩
    rw [boxGap, arcGap_self, max_eq_right (Nat.zero_le _)]
    exact Nat.cast_le.mpr (hd.trans (le_max_right _ _))

end TNLean.PEPS.TorusInformation
