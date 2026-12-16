/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.PEPS.AreaLaw.BirthRegions.Fans.CellFans
import TNLean.PEPS.AreaLaw.BirthRegions.InitialRegions.InitialRegions
import QICLean.ManyBody.Sites.Dyadic.DyadicOrigin
import TNLean.PEPS.AreaLaw.BirthRegions.Layers.NonbeltPrimaries
import TNLean.PEPS.AreaLaw.BirthRegions.Fans.FanRunContacts
import TNLean.PEPS.AreaLaw.BirthRegions.Layers.MeshGeometry
import Mathlib.Analysis.Convex.Topology
import TNLean.PEPS.AreaLaw.BirthRegions.Fans.CellContacts
import QICLean.ManyBody.Sites.Template.Defs

/-!
# Initial region boundaries avoid the integer lattice

Every boundary point of an actual initial birth region lies on an integer
translate of one of the four prescribed supporting lines. Dummy and primary
boundaries come from finitely many dyadic squares. A fan-triangle boundary
comes from the square boundary or from an intersection with another actual
triangle of the same fan; these intersections are radial edges or the center.
The boundary of a run is contained in the union of its constituent triangle
boundaries. Internal seams need not remain boundaries after the union.

The actual vertices lie on the translated integer mesh, and the four allowed
slopes give the supporting-line equations. At the prescribed origin (√2,√3),
these lines avoid all integer lattice sites. Consequently a lattice point
belongs to an initial birth region exactly when it belongs to its interior.
The assertion concerns the initial construction, before recursive repairs.

Source: OpenAI, *A two-dimensional area law from a global spectral gap*,
September 24, 2026, Section 11, `prop:two-families`, lines 154–177,
212–218, 299–323 and 545–559.
Source revision: `openai/math@adc7f1241b42e322a6451854ab7e4b4c146bf78a`.
Independently proved from the manuscript; no upstream Lean proof text is reused.

## Unique initial regions at integer lattice points

The actual closed birth regions cover the plane for a nonempty endpoint set.
At the prescribed translated origin, no lattice point lies on a birth-region
boundary. Closed membership therefore gives membership in the open interior,
and pairwise disjointness gives a unique initial region at each lattice point.
The initial ambient family is retained before stars and recursive repairs.

Source: OpenAI, *A two-dimensional area law from a global spectral gap*,
September 24, 2026, Section 11, `prop:two-families`, lines 154–177,
212–218, 299–323 and 545–559.
Source revision: `openai/math@adc7f1241b42e322a6451854ab7e4b4c146bf78a`.
Independently proved from the manuscript; no upstream Lean proof text is reused.
-/

open ManyBody (IsAllowedSlope dyadicCell dyadicNeighborhood dyadicOrigin
  dyadicOrigin_supporting_lines_avoid_lattice fineLayerIndices integerPoint occupiedCellIndices)

section

noncomputable section

open ManyBody (ambientDilation)

namespace TNLean.PEPS.AreaLaw.Geometry

/-- The four integer-translated supporting-line equations.
Auxiliary to area-law Section 11, `prop:two-families`, lines 545–556. -/
private def onSupportingLine (o x : ℝ × ℝ) : Prop :=
  ∃ m : ℤ, x.1 = o.1 + (m : ℝ) ∨ x.2 = o.2 + (m : ℝ) ∨
    x.1 + x.2 = o.1 + o.2 + (m : ℝ) ∨
    x.1 - x.2 = o.1 - o.2 + (m : ℝ)

/-- An allowed segment through a translated integral point lies on one of the
four supporting lines. Auxiliary to area-law Section 11, `prop:two-families`,
lines 545–556. -/
private theorem segment_onSupportingLine (o : ℝ × ℝ) {u v x : ℝ × ℝ}
    (hu : u ∈ affineMesh o 1) (hs : IsAllowedSlope (v - u))
    (hx : x ∈ segment ℝ u v) : onSupportingLine o x := by
  obtain ⟨n, rfl⟩ := hu
  simp only [one_smul] at hs hx
  rw [segment_eq_image' ℝ] at hx
  obtain ⟨r, _, rfl⟩ := hx
  dsimp [IsAllowedSlope, integerPoint] at hs
  rcases hs with hs | hs | hs | hs
  · refine ⟨n.1, Or.inl ?_⟩
    dsimp [integerPoint]
    rw [hs, mul_zero, add_zero]
  · refine ⟨n.2, Or.inr (Or.inl ?_)⟩
    dsimp [integerPoint]
    rw [hs, mul_zero, add_zero]
  · refine ⟨n.1 - n.2, Or.inr (Or.inr (Or.inr ?_))⟩
    dsimp [integerPoint]
    push_cast
    linear_combination r * hs
  · refine ⟨n.1 + n.2, Or.inr (Or.inr (Or.inl ?_))⟩
    dsimp [integerPoint]
    push_cast
    linear_combination r * hs

/-- A dyadic square frontier lies on translated integral coordinate lines.
Auxiliary to area-law Section 11, `prop:two-families`, lines 151–185 and 545–556. -/
private theorem cell_frontier_onSupportingLine (o : ℝ × ℝ) (ℓ : ℕ)
    (z : ℤ × ℤ) {x : ℝ × ℝ} (hx : x ∈ frontier (dyadicCell o ℓ z)) :
    onSupportingLine o x := by
  have ht : 0 < (2 : ℝ) ^ ℓ := pow_pos zero_lt_two ℓ
  have h₁ : o.1 + (2 : ℝ) ^ ℓ * z.1 < o.1 + (2 : ℝ) ^ ℓ * (z.1 + 1) := by
    nlinarith [ht]
  have h₂ : o.2 + (2 : ℝ) ^ ℓ * z.2 < o.2 + (2 : ℝ) ^ ℓ * (z.2 + 1) := by
    nlinarith [ht]
  rw [dyadicCell, frontier_prod_eq, frontier_Ico h₂, frontier_Ico h₁] at hx
  rcases hx with ⟨-, hy⟩ | ⟨hy, -⟩ <;>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy <;> rcases hy with hy | hy
  exacts [⟨(2 : ℤ) ^ ℓ * z.2, Or.inr (Or.inl (by push_cast; exact hy))⟩,
    ⟨(2 : ℤ) ^ ℓ * (z.2 + 1), Or.inr (Or.inl (by push_cast; exact hy))⟩,
    ⟨(2 : ℤ) ^ ℓ * z.1, Or.inl (by push_cast; exact hy)⟩,
    ⟨(2 : ℤ) ^ ℓ * (z.1 + 1), Or.inl (by push_cast; exact hy)⟩]

/-- Every mark at positive dyadic exponent lies on the translated integer mesh.
Auxiliary to area-law Section 11, `prop:two-families`, lines 325–330 and 545–549. -/
private theorem mark_mem_unitMesh (o : ℝ × ℝ) (ℓ : ℕ) (z : ℤ × ℤ)
    (hℓ : 1 ≤ ℓ) {x : ℝ × ℝ} (hx : x ∈ beltCellMarks o ℓ z) :
    x ∈ affineMesh o 1 := by
  have hxmarks : x ∈ (beltMarks o ℓ {z} : Set (ℝ × ℝ)) := by
    simpa [beltMarks] using hx
  have hmesh := beltMarks_subset_affineMesh o 2 ℓ {z} (by omega) hxmarks
  simpa only [show (2 : ℝ) ^ 2 / 4 = 1 by norm_num] using hmesh

/-- Actual fan-triangle frontiers lie on the prescribed supporting lines.
Auxiliary to area-law Section 11, `prop:two-families`, lines 308–323 and 545–559. -/
private theorem fan_frontier_onSupportingLine (o : ℝ × ℝ) (ℓ : ℕ)
    (z : ℤ × ℤ) (split : Fin 4 → Bool) (hℓ : 1 ≤ ℓ) (i : CellFanSlot split)
    {x : ℝ × ℝ} (hx : x ∈ frontier (cellFanPolygon o ℓ z split i).region) :
    onSupportingLine o x := by
  have hvertices := cellFan_vertices_mem_beltCellMarks o ℓ z split
  have hemesh (j : CellFanSlot split) : cellFanEnd o ℓ z split j ∈ affineMesh o 1 :=
    mark_mem_unitMesh o ℓ z hℓ (hvertices.2 j).2
  rcases cellFanPolygon_frontier_subset_outer_and_radials o ℓ z split i hx with
    hxcell | hxradial
  · exact cell_frontier_onSupportingLine o ℓ z hxcell
  · obtain ⟨j, hxseg⟩ := Set.mem_iUnion.mp hxradial
    rw [segment_symm] at hxseg
    exact segment_onSupportingLine o (hemesh j)
      (cellFanPolygon_base_and_radial_isAllowedSlope o ℓ z split j).2 hxseg

/-- A run boundary is contained in the finite union of its triangle boundaries.
Auxiliary to area-law Section 11, `prop:two-families`, lines 313–323 and 545–559. -/
private theorem run_frontier_onSupportingLine (o : ℝ × ℝ) (ℓ : ℕ)
    (z : ℤ × ℤ) (split : Fin 4 → Bool) (family : CellFanSlot split → Fin 2)
    (hℓ : 1 ≤ ℓ) (R : CellFanRun o ℓ z split family) {x : ℝ × ℝ}
    (hx : x ∈ frontier (cellFanRunRegion o ℓ z split family R)) :
    onSupportingLine o x := by
  rw [cellFanRunRegion] at hx
  have hfinite : R.supp.Finite := Set.toFinite _
  obtain ⟨i, _, hxi⟩ := Set.mem_iUnion₂.mp
    (hfinite.frontier_biUnion_subset (fun i ↦ (cellFanPolygon o ℓ z split i).region) hx)
  exact fan_frontier_onSupportingLine o ℓ z split hℓ i hxi

/-- The dummy boundary comes from the actual finite union of coarse squares.
Auxiliary to area-law Section 11, `prop:two-families`, lines 154–177 and 545–559. -/
private theorem dummy_frontier_onSupportingLine (o : ℝ × ℝ) (k₀ : ℕ)
    (Z : Finset (ℤ × ℤ)) (C : ℕ) {x : ℝ × ℝ}
    (hx : x ∈ frontier (closure (dyadicNeighborhood o k₀ Z C))) :
    onSupportingLine o x := by
  have hn := frontier_closure_subset hx
  rw [dyadicNeighborhood] at hn
  obtain ⟨z, _, hxz⟩ := Set.mem_iUnion₂.mp
    ((ambientDilation (occupiedCellIndices o k₀ Z) C).frontier_biUnion_subset
      (dyadicCell o k₀) hn)
  exact cell_frontier_onSupportingLine o k₀ z hxz

/-- A primary boundary comes from its exact finite closed-cell decomposition.
Auxiliary to area-law Section 11, `prop:two-families`, lines 212–218,
299–323 and 545–559. -/
private theorem primary_frontier_onSupportingLine (o : ℝ × ℝ) (k ℓ p : ℕ)
    (Z : Finset (ℤ × ℤ)) (C : ℕ) (a b : Fin (2 ^ (p - ℓ))) (J : ℤ × ℤ)
    (hℓk : ℓ ≤ k) (hℓp : ℓ ≤ p) {x : ℝ × ℝ}
    (hx : x ∈ frontier (primaryBirthRegion o k ℓ p Z C a.val b.val J)) :
    onSupportingLine o x := by
  classical
  rw [primaryBirthRegion_eq_iUnion_nonbeltCell_closure o k ℓ p Z C a b J hℓk hℓp] at hx
  let F := (fineLayerIndices o k ℓ Z C).filter (fun z ↦
    z ∉ beltCellIndices (fineLayerIndices o k ℓ Z C) (2 ^ (p - ℓ)) a b ∧
      nonbeltPitchIndex ℓ p a.val b.val z = J)
  change x ∈ frontier (⋃ z ∈ F, closure (dyadicCell o ℓ z)) at hx
  obtain ⟨z, _, hxz⟩ := Set.mem_iUnion₂.mp
    (F.frontier_biUnion_subset (fun z ↦ closure (dyadicCell o ℓ z)) hx)
  exact cell_frontier_onSupportingLine o ℓ z (frontier_closure_subset hxz)

/-- The prescribed late layers have integral fine-cell halfsides and midpoints.
Auxiliary to area-law Section 11, `prop:two-families`, lines 200–207 and 545–549. -/
private theorem fineScaleIndex_one_le (k : ℕ) (hk : 50000000 ≤ k) :
    1 ≤ fineScaleIndex k := by
  unfold fineScaleIndex
  apply Nat.le_floor
  have hk' : (50000000 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  norm_num [Exponents.zeta, Exponents.geometryDelta]
  linarith

/-- Every actual initial birth boundary has one of the prescribed supporting
lines. Auxiliary to area-law Section 11, `prop:two-families`, lines 545–559. -/
private theorem initial_frontier_onSupportingLine (o : ℝ × ℝ) (k₀ : ℕ)
    (Z : Finset (ℤ × ℤ)) (C : ℕ)
    (a b : (k : ℕ) → Fin (2 ^ (pitchScaleIndex k - fineScaleIndex k)))
    (hC : 2 ≤ C) (h₀ : 50000000 ≤ k₀)
    (i : InitialRegionIndex o k₀ Z C a b hC h₀) {x : ℝ × ℝ}
    (hx : x ∈ frontier (initialBirthRegion o k₀ Z C a b hC h₀ i)) :
    onSupportingLine o x := by
  rcases i with u | (⟨k, J⟩ | ⟨k, z, R⟩)
  · exact dummy_frontier_onSupportingLine o k₀ Z C hx
  · exact primary_frontier_onSupportingLine o k.val (fineScaleIndex k.val)
      (pitchScaleIndex k.val) Z C (a k.val) (b k.val) J.val (fineScaleIndex_le k.val)
      ((fineScaleIndex_le k.val).trans (le_pitchScaleIndex k.val)) hx
  · exact run_frontier_onSupportingLine o (fineScaleIndex k.val) z.val
      (fineLayerSplitMask o k₀ k.val Z C z.val)
      (beltCellFanColor o k₀ Z C a b k.val z.val hC h₀ k.property z.property)
      (fineScaleIndex_one_le k.val (h₀.trans k.property)) R hx

/-- No integer lattice point lies on an actual initial birth-region boundary
at the prescribed origin. Source: area-law Section 11, `prop:two-families`,
lines 545–559, for the initial construction. -/
theorem initialBirthRegion_frontier_avoid_lattice (k₀ : ℕ)
    (Z : Finset (ℤ × ℤ)) (C : ℕ)
    (a b : (k : ℕ) → Fin (2 ^ (pitchScaleIndex k - fineScaleIndex k)))
    (hC : 2 ≤ C) (h₀ : 50000000 ≤ k₀)
    (i : InitialRegionIndex dyadicOrigin k₀ Z C a b hC h₀) (v : ℤ × ℤ) :
    integerPoint v ∉ frontier (initialBirthRegion dyadicOrigin k₀ Z C a b hC h₀ i) := by
  intro hx
  obtain ⟨m, hm⟩ := initial_frontier_onSupportingLine dyadicOrigin k₀ Z C a b hC h₀ i hx
  have havoid := dyadicOrigin_supporting_lines_avoid_lattice v m
  dsimp [integerPoint] at hm
  rcases hm with hm | hm | hm | hm
  · exact havoid.1 hm
  · exact havoid.2.1 hm
  · exact havoid.2.2.1 hm
  · exact havoid.2.2.2 hm

/-- Initial open-region boundaries also contain no integer lattice point.
Source: area-law Section 11, `prop:two-families`, lines 545–559,
for the initial construction. -/
theorem initialOpenRegion_frontier_avoid_lattice (k₀ : ℕ)
    (Z : Finset (ℤ × ℤ)) (C : ℕ)
    (a b : (k : ℕ) → Fin (2 ^ (pitchScaleIndex k - fineScaleIndex k)))
    (hC : 2 ≤ C) (h₀ : 50000000 ≤ k₀)
    (i : InitialRegionIndex dyadicOrigin k₀ Z C a b hC h₀) (v : ℤ × ℤ) :
    integerPoint v ∉ frontier (initialOpenRegion dyadicOrigin k₀ Z C a b hC h₀ i) := by
  intro hx
  exact initialBirthRegion_frontier_avoid_lattice k₀ Z C a b hC h₀ i v
    (frontier_interior_subset hx)

/-- A lattice point belongs to an actual initial birth region exactly when it
belongs to its initial open interior. Source: area-law Section 11,
`prop:two-families`, lines 545–559, for the initial construction. -/
theorem initialBirthRegion_lattice_mem_iff_initialOpenRegion (k₀ : ℕ)
    (Z : Finset (ℤ × ℤ)) (C : ℕ)
    (a b : (k : ℕ) → Fin (2 ^ (pitchScaleIndex k - fineScaleIndex k)))
    (hC : 2 ≤ C) (h₀ : 50000000 ≤ k₀)
    (i : InitialRegionIndex dyadicOrigin k₀ Z C a b hC h₀) (v : ℤ × ℤ) :
    integerPoint v ∈ initialBirthRegion dyadicOrigin k₀ Z C a b hC h₀ i ↔
      integerPoint v ∈ initialOpenRegion dyadicOrigin k₀ Z C a b hC h₀ i := by
  constructor
  · intro hv
    exact (mem_interior_iff_notMem_frontier hv).mpr
      (initialBirthRegion_frontier_avoid_lattice k₀ Z C a b hC h₀ i v)
  · intro hv
    exact interior_subset hv

end TNLean.PEPS.AreaLaw.Geometry
end

end

section

namespace TNLean.PEPS.AreaLaw.Geometry

/-- Every integer lattice point belongs to exactly one actual initial open
region at the prescribed origin, for a nonempty endpoint set.
Source: area-law Section 11, `prop:two-families`, lines 154–177,
212–218, 299–323 and 545–559. -/
theorem exists_unique_initialOpenRegion_integerPoint (k₀ : ℕ)
    (Z : Finset (ℤ × ℤ)) (C : ℕ)
    (a b : (k : ℕ) → Fin (2 ^ (pitchScaleIndex k - fineScaleIndex k)))
    (hC : 2 ≤ C) (h₀ : 50000000 ≤ k₀) (hZ : Z.Nonempty) (v : ℤ × ℤ) :
    ∃! i : InitialRegionIndex dyadicOrigin k₀ Z C a b hC h₀,
      integerPoint v ∈ initialOpenRegion dyadicOrigin k₀ Z C a b hC h₀ i := by
  have hcover := initialBirthRegions_cover dyadicOrigin k₀ Z C a b hC h₀ hZ
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp
    (hcover.symm ▸ Set.mem_univ (integerPoint v))
  have hiopen := (initialBirthRegion_lattice_mem_iff_initialOpenRegion
    k₀ Z C a b hC h₀ i v).mp hi
  refine ⟨i, hiopen, ?_⟩
  intro j hj
  by_contra hji
  exact Set.disjoint_left.mp
    (initialOpenRegion_pairwise_disjoint dyadicOrigin k₀ Z C a b hC h₀ hji) hj hiopen

end TNLean.PEPS.AreaLaw.Geometry

end

noncomputable section InitialStarFrontiers

open ManyBody (IsAllowedSlope dyadicCell dyadicCell_subset_dyadicLayer_of_mem_fineLayerIndices
  dyadicLayer dyadicNeighborhood fineLayerIndices isAllowedSlope_sub_of_mem_affineSpan_pair
  occupiedCellIndices ambientDilation)

namespace TNLean.PEPS.AreaLaw.Geometry

/-- A sufficiently close allowed mesh segment lies on an allowed line through
the reference mesh point. Auxiliary to Section 11, `geometry:initial-stars`,
lines 352–359. -/
private theorem near_mesh_segment_allowed {o : ℝ × ℝ} {d : ℝ} (hd : 0 < d)
    {p q v x : ℝ × ℝ} (hp : p ∈ affineMesh o d) (hq : q ∈ affineMesh o d)
    (hv : v ∈ affineMesh o d) (hs : IsAllowedSlope (q - p))
    (hx : x ∈ segment ℝ p q) (hnear : dist v x < d / 2) :
    IsAllowedSlope (x - v) := by
  have hxline : x ∈ affineSpan ℝ {p, q} := by
    rw [segment_eq_image_lineMap ℝ] at hx
    obtain ⟨r, _, rfl⟩ := hx
    exact AffineMap.lineMap_mem_affineSpan_pair _ _ _
  have hvline : v ∈ affineSpan ℝ {p, q} := by
    by_contra hout
    exact (not_le_of_gt hnear) (affineMesh_line_dist_ge hd hp hq hv hs hout hxline)
  exact isAllowedSlope_sub_of_mem_affineSpan_pair hs hvline hxline

/-- One cell's marks inherit the existing quarter-mesh inclusion.
Auxiliary to Section 11, `geometry:initial-stars`, lines 352–359. -/
private theorem marks_subset_quarter_mesh (o : ℝ × ℝ) (ℓ j : ℕ)
    (z : ℤ × ℤ) (hℓj : ℓ ≤ j + 1) :
    (beltCellMarks o j z : Set (ℝ × ℝ)) ⊆ affineMesh o ((2 : ℝ) ^ ℓ / 4) := by
  classical
  simpa only [beltMarks, Finset.singleton_biUnion] using
    beltMarks_subset_affineMesh o ℓ j {z} hℓj

/-- A whole cell-side contact close to a common-mesh mark has an allowed
direction from that mark. Auxiliary to Section 11, `geometry:initial-stars`,
lines 352–359. -/
private theorem cell_frontier_near_mesh_allowed (o : ℝ × ℝ) (ℓ : ℕ)
    (z : ℤ × ℤ) {d : ℝ} (hd : 0 < d) {v x : ℝ × ℝ}
    (hmarks : (beltCellMarks o ℓ z : Set (ℝ × ℝ)) ⊆ affineMesh o d)
    (hv : v ∈ affineMesh o d) (hx : x ∈ frontier (dyadicCell o ℓ z))
    (hnear : dist v x < d / 2) : IsAllowedSlope (x - v) := by
  obtain ⟨s, hs⟩ := exists_dyadicCellSide_of_mem_frontier o ℓ z x hx
  have hvertices := (cellFan_vertices_mem_beltCellMarks o ℓ z (fun _ ↦ false)).2 ⟨s, 0⟩
  have hslopes := cellFanPolygon_base_and_radial_isAllowedSlope
    o ℓ z (fun _ ↦ false) ⟨s, 0⟩
  exact near_mesh_segment_allowed hd (hmarks hvertices.1) (hmarks hvertices.2)
    hv hslopes.1 hs hnear

/-- A nearby point of an actual closed fine cell derives the quarter mesh
for that cell's marks and the reference mark.
Auxiliary to Section 11, `geometry:initial-stars`, lines 352–359. -/
private theorem fine_cell_near_mesh
    (o : ℝ × ℝ) (k h : ℕ) (Z : Finset (ℤ × ℤ)) (C : ℕ)
    (z w : ℤ × ℤ) (v x : ℝ × ℝ) (hC : 2 ≤ C) (hk : 50000000 ≤ k)
    (hz : z ∈ fineLayerIndices o k (fineScaleIndex k) Z C)
    (hw : w ∈ fineLayerIndices o h (fineScaleIndex h) Z C)
    (hv : v ∈ beltCellMarks o (fineScaleIndex k) z)
    (hx : x ∈ closure (dyadicCell o (fineScaleIndex h) w))
    (hnear : dist v x < (2 : ℝ) ^ fineScaleIndex k / 32) :
    ((beltCellMarks o (fineScaleIndex k) z : Set (ℝ × ℝ)) ∪
      (beltCellMarks o (fineScaleIndex h) w : Set (ℝ × ℝ))) ⊆
      affineMesh o ((2 : ℝ) ^ fineScaleIndex k / 4) := by
  have ht : 0 < (2 : ℝ) ^ fineScaleIndex k := pow_pos zero_lt_two _
  have hxball : x ∈ Metric.closedBall v (10 * (2 : ℝ) ^ fineScaleIndex k) :=
    Metric.mem_closedBall'.mpr (by linarith)
  exact (fineLayer_near_mark_quarter_mesh o k h Z C z w v hC hk hz hw hv
    ⟨x, hx, hxball⟩).2.2

/-- An actual fine-square frontier point sufficiently close to a reference
mark lies on an allowed line through it. Auxiliary to Section 11,
`geometry:initial-stars`, lines 352–359. -/
private theorem fine_cell_frontier_near_allowed
    (o : ℝ × ℝ) (k h : ℕ) (Z : Finset (ℤ × ℤ)) (C : ℕ)
    (z w : ℤ × ℤ) (v x : ℝ × ℝ) (hC : 2 ≤ C) (hk : 50000000 ≤ k)
    (hz : z ∈ fineLayerIndices o k (fineScaleIndex k) Z C)
    (hw : w ∈ fineLayerIndices o h (fineScaleIndex h) Z C)
    (hv : v ∈ beltCellMarks o (fineScaleIndex k) z)
    (hx : x ∈ frontier (dyadicCell o (fineScaleIndex h) w))
    (hnear : dist v x < (2 : ℝ) ^ fineScaleIndex k / 32) :
    IsAllowedSlope (x - v) := by
  have hmesh := fine_cell_near_mesh o k h Z C z w v x hC hk hz hw hv
    (frontier_subset_closure hx) hnear
  have ht : 0 < (2 : ℝ) ^ fineScaleIndex k := pow_pos zero_lt_two _
  exact cell_frontier_near_mesh_allowed o (fineScaleIndex h) w
    (by positivity : 0 < (2 : ℝ) ^ fineScaleIndex k / 4)
    (fun y hy ↦ hmesh (Or.inr hy)) (hmesh (Or.inl hv)) hx (by linarith)

/-- Every actual fan frontier reduces to an outer side or a carried radial
segment. Auxiliary to Section 11, `prop:two-families`, lines 308–323,
and `geometry:initial-stars`, lines 352–359. -/
private theorem fine_fan_frontier_near_allowed
    (o : ℝ × ℝ) (k h : ℕ) (Z : Finset (ℤ × ℤ)) (C : ℕ)
    (z w : ℤ × ℤ) (v x : ℝ × ℝ) (split : Fin 4 → Bool) (j : CellFanSlot split)
    (hC : 2 ≤ C) (hk : 50000000 ≤ k)
    (hz : z ∈ fineLayerIndices o k (fineScaleIndex k) Z C)
    (hw : w ∈ fineLayerIndices o h (fineScaleIndex h) Z C)
    (hv : v ∈ beltCellMarks o (fineScaleIndex k) z)
    (hx : x ∈ frontier (cellFanPolygon o (fineScaleIndex h) w split j).region)
    (hnear : dist v x < (2 : ℝ) ^ fineScaleIndex k / 32) :
    IsAllowedSlope (x - v) := by
  rcases cellFanPolygon_frontier_subset_outer_and_radials o (fineScaleIndex h)
      w split j hx with hxcell | hxradial
  · exact fine_cell_frontier_near_allowed o k h Z C z w v x hC hk hz hw hv hxcell hnear
  · obtain ⟨l, hxl⟩ := Set.mem_iUnion.mp hxradial
    have hsub : (cellFanPolygon o (fineScaleIndex h) w split j).region ⊆
        closure (dyadicCell o (fineScaleIndex h) w) := by
      intro y hy
      exact (cellFanPolygons_cover o (fineScaleIndex h) w split) ▸
        Set.mem_iUnion.mpr ⟨j, hy⟩
    have hxcell := closure_minimal hsub isClosed_closure (frontier_subset_closure hx)
    have hmesh := fine_cell_near_mesh o k h Z C z w v x hC hk hz hw hv hxcell hnear
    have hvertices := cellFan_vertices_mem_beltCellMarks o (fineScaleIndex h) w split
    have hslopes := cellFanPolygon_base_and_radial_isAllowedSlope
      o (fineScaleIndex h) w split l
    have ht : 0 < (2 : ℝ) ^ fineScaleIndex k := pow_pos zero_lt_two _
    rw [segment_symm] at hxl
    exact near_mesh_segment_allowed
      (by positivity : 0 < (2 : ℝ) ^ fineScaleIndex k / 4)
      (hmesh (Or.inr (hvertices.2 l).2)) (hmesh (Or.inr hvertices.1))
      (hmesh (Or.inl hv)) hslopes.2 hxl (by linarith)

/-- A nearby dummy frontier forces the initial reference layer; its coarse
side endpoints then belong to the same quarter mesh.
Auxiliary to Section 11, `geometry:initial-stars`, lines 352–359,
and `geometry:layer-distance`, lines 179–191. -/
private theorem dummy_frontier_near_allowed
    (o : ℝ × ℝ) (k₀ k : ℕ) (Z : Finset (ℤ × ℤ)) (C : ℕ)
    (z : ℤ × ℤ) (v x : ℝ × ℝ) (hC : 2 ≤ C) (hk : 50000000 ≤ k) (hk₀ : k₀ ≤ k)
    (hz : z ∈ fineLayerIndices o k (fineScaleIndex k) Z C)
    (hv : v ∈ beltCellMarks o (fineScaleIndex k) z)
    (hx : x ∈ frontier (closure (dyadicNeighborhood o k₀ Z C)))
    (hnear : dist v x < (2 : ℝ) ^ fineScaleIndex k / 32) :
    IsAllowedSlope (x - v) := by
  have hxN : x ∈ closure (dyadicNeighborhood o k₀ Z C) := by
    simpa only [closure_closure] using frontier_subset_closure hx
  have hvD : v ∈ closure (dyadicLayer o k Z C) :=
    closure_mono (dyadicCell_subset_dyadicLayer_of_mem_fineLayerIndices o k
      (fineScaleIndex k) Z C z (fineScaleIndex_le k) hz)
      (beltCellMarks_subset_closure_dyadicCell o (fineScaleIndex k) z hv)
  have ht : 0 < (2 : ℝ) ^ fineScaleIndex k := pow_pos zero_lt_two _
  have hkeq : k = k₀ := by
    by_contra hne
    have hsep := dyadicNeighborhood_dist_later_layer_fineScale o k₀ k Z C x v
      hC hk (by omega) hxN hvD
    rw [dist_comm x v] at hsep
    linarith
  have hfront := frontier_closure_subset hx
  rw [dyadicNeighborhood] at hfront
  obtain ⟨w, _, hxw⟩ := Set.mem_iUnion₂.mp
    ((ambientDilation (occupiedCellIndices o k₀ Z) C).frontier_biUnion_subset
      (dyadicCell o k₀) hfront)
  have hmarks := marks_subset_quarter_mesh o (fineScaleIndex k) k₀ w
    (by have := fineScaleIndex_le k; omega)
  have hvmesh := marks_subset_quarter_mesh o (fineScaleIndex k) (fineScaleIndex k) z
    (by omega) hv
  exact cell_frontier_near_mesh_allowed o k₀ w
    (by positivity : 0 < (2 : ℝ) ^ fineScaleIndex k / 4) hmarks hvmesh hxw
    (by linarith)

/-- An actual initial birth frontier within one thirty-second of a reference
fine-cell side lies on an allowed line through the actual reference mark.
Source: Section 11, `geometry:initial-stars`, lines 333–370, especially 352–359;
the actual initial identifiers are constructed in `prop:two-families`,
lines 154–177, 212–218 and 299–323. -/
theorem initialBirthRegion_frontier_near_mark_allowed
    (o : ℝ × ℝ) (k₀ : ℕ) (Z : Finset (ℤ × ℤ)) (C : ℕ)
    (a b : (h : ℕ) → Fin (2 ^ (pitchScaleIndex h - fineScaleIndex h)))
    (hC : 2 ≤ C) (h₀ : 50000000 ≤ k₀) (k : ℕ) (z : ℤ × ℤ) (v x : ℝ × ℝ)
    (hk₀ : k₀ ≤ k) (hz : z ∈ fineLayerIndices o k (fineScaleIndex k) Z C)
    (hv : v ∈ beltCellMarks o (fineScaleIndex k) z)
    (i : InitialRegionIndex o k₀ Z C a b hC h₀)
    (hx : x ∈ frontier (initialBirthRegion o k₀ Z C a b hC h₀ i))
    (hnear : dist v x < (2 : ℝ) ^ fineScaleIndex k / 32) :
    IsAllowedSlope (x - v) := by
  classical
  have hk : 50000000 ≤ k := h₀.trans hk₀
  rcases i with u | (⟨h, J⟩ | ⟨h, w, R⟩)
  · exact dummy_frontier_near_allowed o k₀ k Z C z v x hC hk hk₀ hz hv hx hnear
  · change x ∈ frontier (primaryBirthRegion o h.val (fineScaleIndex h.val)
      (pitchScaleIndex h.val) Z C (a h.val).val (b h.val).val J.val) at hx
    rw [primaryBirthRegion_eq_iUnion_nonbeltCell_closure o h.val (fineScaleIndex h.val)
      (pitchScaleIndex h.val) Z C (a h.val) (b h.val) J.val (fineScaleIndex_le h.val)
      ((fineScaleIndex_le h.val).trans (le_pitchScaleIndex h.val))] at hx
    let F := (fineLayerIndices o h.val (fineScaleIndex h.val) Z C).filter (fun w ↦
      w ∉ beltCellIndices (fineLayerIndices o h.val (fineScaleIndex h.val) Z C)
        (2 ^ (pitchScaleIndex h.val - fineScaleIndex h.val)) (a h.val) (b h.val) ∧
      nonbeltPitchIndex (fineScaleIndex h.val) (pitchScaleIndex h.val)
        (a h.val).val (b h.val).val w = J.val)
    change x ∈ frontier (⋃ w ∈ F, closure (dyadicCell o (fineScaleIndex h.val) w)) at hx
    obtain ⟨w, hw, hxw⟩ := Set.mem_iUnion₂.mp
      (F.frontier_biUnion_subset (fun w ↦ closure (dyadicCell o (fineScaleIndex h.val) w)) hx)
    exact fine_cell_frontier_near_allowed o k h.val Z C z w v x hC hk hz
      (Finset.mem_filter.mp hw).1 hv (frontier_closure_subset hxw) hnear
  · change x ∈ frontier (cellFanRunRegion o (fineScaleIndex h.val) w.val
      (fineLayerSplitMask o k₀ h.val Z C w.val)
      (beltCellFanColor o k₀ Z C a b h.val w.val hC h₀ h.property w.property) R) at hx
    rw [cellFanRunRegion] at hx
    obtain ⟨j, _, hxj⟩ := Set.mem_iUnion₂.mp
      ((Set.toFinite R.supp).frontier_biUnion_subset
        (fun j ↦ (cellFanPolygon o (fineScaleIndex h.val) w.val
          (fineLayerSplitMask o k₀ h.val Z C w.val) j).region) hx)
    exact fine_fan_frontier_near_allowed o k h.val Z C z w.val v x
      (fineLayerSplitMask o k₀ h.val Z C w.val) j hC hk hz
      (Finset.mem_filter.mp w.property).1 hv hxj hnear

end TNLean.PEPS.AreaLaw.Geometry

end InitialStarFrontiers
