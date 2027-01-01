/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Tips.Radii
public import TNLean.PEPS.Approximation.Cells.AngularCellGeometry

/-!
# A collar at one scale

The outer region on the second side is the preceding core itself.
Only the first side needs rounding to the fixed mesh, since the
conditional information estimate adds cells on that side.
-/

@[expose] public section

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator

namespace TNLean.PEPS.Approximation.Tips

open AngularGrid

variable {m k : ℕ} {D s : ℝ} {h : SquareLatticeVertex m m → ℝ}
  {U E : Finset (SquareLatticeVertex m m)}

noncomputable section

/-- Sites of the target already present at resolution `s`. -/
def retained (h : SquareLatticeVertex m m → ℝ) (s : ℝ)
    (U : Finset (SquareLatticeVertex m m)) := U.filter fun x ↦ s ≤ h x

open Classical in
/-- Physical sites in the smaller balls. -/
def core (h : SquareLatticeVertex m m → ℝ) (s : ℝ)
    (U : Finset (SquareLatticeVertex m m)) :=
  Finset.univ.filter fun x ↦ ∃ z ∈ U, gap x z ≤ radius s (h z)

/-- Larger balls, before rounding. -/
def halo (h : SquareLatticeVertex m m → ℝ) (s : ℝ)
    (U : Finset (SquareLatticeVertex m m)) : Set (ℝ × ℝ) :=
  {x | ∃ z ∈ U, dist x (sitePosition m z) ≤ outer s (h z)}

open Classical in
/-- All physical sites in cells touched by the larger balls. -/
def rounded (h : SquareLatticeVertex m m → ℝ) (s : ℝ)
    (U : Finset (SquareLatticeVertex m m)) :=
  Finset.univ.filter fun x ↦ sitePosition m x ∈ selectedRegion 0 (1 / 2 * s) 0 (halo h s U)

variable {x : SquareLatticeVertex m m}

theorem mem_core : x ∈ core h s U ↔ ∃ z ∈ U, gap x z ≤ radius s (h z) := by
  simp [core]

theorem mem_rounded : x ∈ rounded h s U ↔
    sitePosition m x ∈ selectedRegion 0 (1 / 2 * s) 0 (halo h s U) := by
  simp [rounded]

theorem core_contains (g : Profile h k D) (hs : 1 ≤ s) :
    U ⊆ core h s U := by
  intro x hx
  exact mem_core.mpr ⟨x, hx, by simpa [gap] using radius_nonneg hs (g.nonneg x)⟩

theorem rounded_contains (hs : 1 ≤ s) (hx : sitePosition m x ∈ halo h s U) :
    x ∈ rounded h s U :=
  mem_rounded.mpr (near_subset_selectedRegion _ (by positivity)
    ⟨_, hx, (dist_self _).le⟩)

theorem selected_near (hs : 1 ≤ s) {a : ℝ × ℝ}
    (ha : a ∈ selectedRegion 0 (1 / 2 * s) 0 (halo h s U)) :
    ∃ z ∈ U, dist a (sitePosition m z) ≤ radius (2 * s) (h z) := by
  obtain ⟨b, ⟨z, hz, hb⟩, hd⟩ := selectedRegion_subset_near _ (by positivity) ha
  exact ⟨z, hz, (dist_triangle a b _).trans (by unfold outer at hb; linarith)⟩

theorem rounded_subset (hs : 1 ≤ s) : rounded h s U ⊆ core h (2 * s) U :=
  fun _ hx ↦ mem_core.mpr (selected_near hs (mem_rounded.mp hx))

theorem Profile.inside (g : Profile h k D) (hs : 1 ≤ s) (hx : x ∈ core h s U)
    {y : SquareLatticeVertex m m} (hy : gap x y ≤ depth s (h x)) :
    y ∈ rounded h s U := by
  obtain ⟨z, hz, hd⟩ := mem_core.mp hx
  apply rounded_contains hs
  refine ⟨z, hz, (dist_triangle _ (sitePosition m x) _).trans ?_⟩
  rw [dist_comm (sitePosition m y), add_comm]
  exact (add_le_add_right hy _).trans (g.depth_le hs hd)

end

end TNLean.PEPS.Approximation.Tips
