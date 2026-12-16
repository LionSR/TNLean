/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.PEPS.Examples.CZX.CZXSimpleRegionDensity
import TNLean.PEPS.Graph.Torus.TorusRectangleRegion

/-!
# Nonrectangular L-shape witness for the CZX PEPS simple-dual-boundary theorem

On every discrete torus with `width, height ≥ 3`, the three-site L-shaped region
`czxLShape = {(0, 0), (1, 0), (0, 1)}` is provably distinct from every cyclic coordinate rectangle
(`czxLShape_ne_torusArcRectangle`) and carries an explicit `SimpleDualBoundary czxLShape 8`
(`czxLShapeSimpleDualBoundary`) with a genuine concave corner at plaquette `(1, 1)`. Instantiating
`SimpleDualBoundary.regionPhysicalProductMatrix_boundaryMatrix_czxBoundaryFamily` on this witness
shows that the physical on-site CZX symmetry acts on the `2 ^ 8`-dimensional reduced-density
support as the 4-site blocked generator of `czxBoundaryFamily`.

**Scope restriction (simple torus graph):** both periods are at least three; see
`docs/paper-gaps/rmp_peps_examples_small_torus.tex`.

## Main definitions and results

* `TNLean.PEPS.czxLShape`: the three-site L-shaped region `{(0, 0), (1, 0), (0, 1)}`.
* `TNLean.PEPS.czxLShape_ne_torusArcRectangle`: proof that `czxLShape` is nonrectangular.
* `TNLean.PEPS.czxLShapeSimpleDualBoundary`: explicit `SimpleDualBoundary` of perimeter `8`.
* `TNLean.PEPS.regionPhysicalProductMatrix_czxLShape_czxBoundaryFamily`: anomalous boundary
  intertwiner on the L-shape.
-/

noncomputable section

open ManyBody (Edge)
open MPOTensor MPOTensor.GroupFamily
open scoped BigOperators Matrix

namespace TNLean.PEPS

variable {width height : ℕ} [NeZero width] [NeZero height] [Fact (2 < width)] [Fact (2 < height)]
local instance : Fact (1 < width) := ⟨by have := Fact.out (p := 2 < width); omega⟩
local instance : Fact (1 < height) := ⟨by have := Fact.out (p := 2 < height); omega⟩

/-- The three-site L-shape `{(0, 0), (1, 0), (0, 1)}` on the discrete torus. -/
def czxLShape : Finset (TorusVertex width height) :=
  {(0, 0), (1, 0), (0, 1)}

private theorem zmod_zero_ne_one {n : ℕ} [Fact (2 < n)] : (0 : ZMod n) ≠ 1 := by
  have : Fact (1 < n) := ⟨by have := Fact.out (p := 2 < n); omega⟩
  exact zero_ne_one

private theorem zmod_zero_ne_two {n : ℕ} [Fact (2 < n)] : (0 : ZMod n) ≠ 2 := by
  intro h
  have hcast : ((0 : ℕ) : ZMod n) = ((2 : ℕ) : ZMod n) := by simpa using h
  have hval := congrArg ZMod.val hcast
  have hn : 2 < n := Fact.out
  rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt hn] at hval
  omega

private theorem zmod_one_ne_two {n : ℕ} [Fact (2 < n)] : (1 : ZMod n) ≠ 2 := by
  intro h
  have hcast : ((1 : ℕ) : ZMod n) = ((2 : ℕ) : ZMod n) := by simpa using h
  have hval := congrArg ZMod.val hcast
  have hn : 2 < n := Fact.out
  rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt hn] at hval
  omega

private theorem zmod_neg_one_ne_zero {n : ℕ} [Fact (2 < n)] : (-1 : ZMod n) ≠ 0 :=
  neg_ne_zero.mpr (zmod_zero_ne_one.symm)

private theorem zmod_neg_one_ne_one {n : ℕ} [Fact (2 < n)] : (-1 : ZMod n) ≠ 1 := by
  intro h
  have h2 : (2 : ZMod n) = 0 := by
    have := congrArg (fun x : ZMod n ↦ x + 1) h
    simpa [one_add_one_eq_two] using this.symm
  exact zmod_zero_ne_two h2.symm

/-- `czxLShape` is not a coordinate rectangle (neither bounded nor wrapping). -/
theorem czxLShape_ne_torusArcRectangle (s : TorusVertex width height) (xLen yLen : ℕ) :
    czxLShape (width := width) (height := height) ≠ torusArcRectangle s xLen yLen := by
  intro h
  have h10 : ((1 : ZMod width), (0 : ZMod height)) ∈ torusArcRectangle s xLen yLen := by
    rw [← h]; simp [czxLShape]
  have h01 : ((0 : ZMod width), (1 : ZMod height)) ∈ torusArcRectangle s xLen yLen := by
    rw [← h]; simp [czxLShape]
  rw [mem_torusArcRectangle] at h10 h01
  have h11 : ((1 : ZMod width), (1 : ZMod height)) ∈ torusArcRectangle s xLen yLen :=
    (mem_torusArcRectangle s xLen yLen _).mpr ⟨h10.1, h01.2⟩
  rw [← h] at h11
  simp only [czxLShape, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h11
  rcases h11 with ⟨hx, _⟩ | ⟨_, hy⟩ | ⟨hx, _⟩
  · exact zmod_zero_ne_one hx.symm
  · exact zmod_zero_ne_one hy.symm
  · exact zmod_zero_ne_one hx.symm

private def czxLShapeEdge : Fin 8 → Edge (torusGraph width height)
  | 0 => torusRightEdge (-1, 0)
  | 1 => torusRightEdge (-1, 1)
  | 2 => torusUpEdge (0, 1)
  | 3 => torusRightEdge (0, 1)
  | 4 => torusUpEdge (1, 0)
  | 5 => torusRightEdge (1, 0)
  | 6 => torusUpEdge (1, -1)
  | 7 => torusUpEdge (0, -1)

private def czxLShapePlaquette : Fin 8 → TorusVertex width height
  | 0 => (0, 0)
  | 1 => (0, 1)
  | 2 => (0, 2)
  | 3 => (1, 2)
  | 4 => (1, 1)
  | 5 => (2, 1)
  | 6 => (2, 0)
  | 7 => (1, 0)

private theorem czxLShapeEdge_isBoundary (i : Fin 8) :
    ManyBody.IsRegionBoundaryEdge (czxLShape (width := width) (height := height))
      (czxLShapeEdge i) := by
  fin_cases i
  · change ManyBody.IsRegionBoundaryEdge czxLShape (torusRightEdge (-1, 0))
    rw [isRegionBoundaryEdge_torusRightEdge_iff]
    exact Or.inr ⟨by simp [czxLShape, zmod_neg_one_ne_one], by simp [czxLShape]⟩
  · change ManyBody.IsRegionBoundaryEdge czxLShape (torusRightEdge (-1, 1))
    rw [isRegionBoundaryEdge_torusRightEdge_iff]
    exact Or.inr ⟨by simp [czxLShape, zmod_neg_one_ne_one], by simp [czxLShape]⟩
  · change ManyBody.IsRegionBoundaryEdge czxLShape (torusUpEdge (0, 1))
    rw [isRegionBoundaryEdge_torusUpEdge_iff]
    exact Or.inl ⟨by simp [czxLShape],
      by simp [czxLShape, one_add_one_eq_two, zmod_zero_ne_two.symm, zmod_one_ne_two.symm]⟩
  · change ManyBody.IsRegionBoundaryEdge czxLShape (torusRightEdge (0, 1))
    rw [isRegionBoundaryEdge_torusRightEdge_iff]
    exact Or.inl ⟨by simp [czxLShape],
      by simp [czxLShape, zmod_zero_ne_one.symm]⟩
  · change ManyBody.IsRegionBoundaryEdge czxLShape (torusUpEdge (1, 0))
    rw [isRegionBoundaryEdge_torusUpEdge_iff]
    exact Or.inl ⟨by simp [czxLShape],
      by simp [czxLShape, zmod_zero_ne_one.symm]⟩
  · change ManyBody.IsRegionBoundaryEdge czxLShape (torusRightEdge (1, 0))
    rw [isRegionBoundaryEdge_torusRightEdge_iff]
    exact Or.inl ⟨by simp [czxLShape],
      by simp [czxLShape, one_add_one_eq_two, zmod_zero_ne_two.symm, zmod_one_ne_two.symm]⟩
  · change ManyBody.IsRegionBoundaryEdge czxLShape (torusUpEdge (1, -1))
    rw [isRegionBoundaryEdge_torusUpEdge_iff]
    exact Or.inr ⟨by simp [czxLShape, zmod_neg_one_ne_one], by simp [czxLShape]⟩
  · change ManyBody.IsRegionBoundaryEdge czxLShape (torusUpEdge (0, -1))
    rw [isRegionBoundaryEdge_torusUpEdge_iff]
    exact Or.inr ⟨by simp [czxLShape, zmod_neg_one_ne_one], by simp [czxLShape]⟩

private theorem czxLShapeEdge_injective :
    Function.Injective (czxLShapeEdge (width := width) (height := height)) := by
  intro i j h
  fin_cases i <;> fin_cases j <;>
    simp only [czxLShapeEdge] at h
  all_goals first
    | rfl
    | exact absurd h (torusRightEdge_ne_torusUpEdge _ _)
    | exact absurd h.symm (torusRightEdge_ne_torusUpEdge _ _)
    | (have hv := torusRightEdge_injective h
       simp only [Prod.mk.injEq] at hv
       rcases hv with ⟨h1, h2⟩
       first
         | exact absurd h1 zmod_neg_one_ne_zero
         | exact absurd h1 zmod_neg_one_ne_one
         | exact absurd h1.symm zmod_neg_one_ne_zero
         | exact absurd h1.symm zmod_neg_one_ne_one
         | exact absurd h1 zmod_zero_ne_one
         | exact absurd h1.symm zmod_zero_ne_one
         | exact absurd h2 zmod_zero_ne_one
         | exact absurd h2.symm zmod_zero_ne_one)
    | (have hv := torusUpEdge_injective h
       simp only [Prod.mk.injEq] at hv
       rcases hv with ⟨h1, h2⟩
       first
         | exact absurd h1 zmod_zero_ne_one
         | exact absurd h1.symm zmod_zero_ne_one
         | exact absurd h2 zmod_neg_one_ne_zero
         | exact absurd h2.symm zmod_neg_one_ne_zero
         | exact absurd h2 zmod_neg_one_ne_one
         | exact absurd h2.symm zmod_neg_one_ne_one)

private theorem czxLShapeEdge_surjective
    (e : {e : Edge (torusGraph width height) //
      ManyBody.IsRegionBoundaryEdge (czxLShape (width := width) (height := height)) e}) :
    ∃ i : Fin 8, czxLShapeEdge i = e.val := by
  rcases e with ⟨e, he⟩
  dsimp only
  obtain ⟨c, rfl⟩ := torusEdgeEquiv.surjective e
  rcases c with v | v
  · change ManyBody.IsRegionBoundaryEdge czxLShape (torusRightEdge v) at he
    change ∃ i : Fin 8, czxLShapeEdge i = torusRightEdge v
    rw [isRegionBoundaryEdge_torusRightEdge_iff] at he
    rcases he with ⟨hv, hw⟩ | ⟨hv, hw⟩
    · simp only [czxLShape, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · exact absurd (by simp [czxLShape]) hw
      · exact ⟨5, rfl⟩
      · exact ⟨3, rfl⟩
    · simp only [czxLShape, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with h | h | h
      · obtain ⟨h1, h2⟩ := Prod.mk.inj h
        have hv_eq : v = (-1, 0) :=
          Prod.ext (by rw [← add_sub_cancel_right v.1 1, h1]; ring) h2
        exact ⟨0, by rw [hv_eq]; rfl⟩
      · obtain ⟨h1, h2⟩ := Prod.mk.inj h
        have hv_eq : v = (0, 0) :=
          Prod.ext (by rw [← add_sub_cancel_right v.1 1, h1]; ring) h2
        exact absurd (by rw [hv_eq]; simp [czxLShape]) hv
      · obtain ⟨h1, h2⟩ := Prod.mk.inj h
        have hv_eq : v = (-1, 1) :=
          Prod.ext (by rw [← add_sub_cancel_right v.1 1, h1]; ring) h2
        exact ⟨1, by rw [hv_eq]; rfl⟩
  · change ManyBody.IsRegionBoundaryEdge czxLShape (torusUpEdge v) at he
    change ∃ i : Fin 8, czxLShapeEdge i = torusUpEdge v
    rw [isRegionBoundaryEdge_torusUpEdge_iff] at he
    rcases he with ⟨hv, hw⟩ | ⟨hv, hw⟩
    · simp only [czxLShape, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · exact absurd (by simp [czxLShape]) hw
      · exact ⟨4, rfl⟩
      · exact ⟨2, rfl⟩
    · simp only [czxLShape, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with h | h | h
      · obtain ⟨h1, h2⟩ := Prod.mk.inj h
        have hv_eq : v = (0, -1) :=
          Prod.ext h1 (by rw [← add_sub_cancel_right v.2 1, h2]; ring)
        exact ⟨7, by rw [hv_eq]; rfl⟩
      · obtain ⟨h1, h2⟩ := Prod.mk.inj h
        have hv_eq : v = (1, -1) :=
          Prod.ext h1 (by rw [← add_sub_cancel_right v.2 1, h2]; ring)
        exact ⟨6, by rw [hv_eq]; rfl⟩
      · obtain ⟨h1, h2⟩ := Prod.mk.inj h
        have hv_eq : v = (0, 0) :=
          Prod.ext h1 (by rw [← add_sub_cancel_right v.2 1, h2]; ring)
        exact absurd (by rw [hv_eq]; simp [czxLShape]) hv

omit [NeZero width] [NeZero height] in
private theorem czxLShapePlaquette_injective :
    Function.Injective (czxLShapePlaquette (width := width) (height := height)) := by
  intro i j h
  fin_cases i <;> fin_cases j <;>
    simp only [czxLShapePlaquette, Prod.mk.injEq] at h
  all_goals first
    | rfl
    | (rcases h with ⟨h1, h2⟩
       first
         | exact absurd h1 zmod_zero_ne_one
         | exact absurd h1.symm zmod_zero_ne_one
         | exact absurd h1 zmod_zero_ne_two
         | exact absurd h1.symm zmod_zero_ne_two
         | exact absurd h1 zmod_one_ne_two
         | exact absurd h1.symm zmod_one_ne_two
         | exact absurd h2 zmod_zero_ne_one
         | exact absurd h2.symm zmod_zero_ne_one
         | exact absurd h2 zmod_zero_ne_two
         | exact absurd h2.symm zmod_zero_ne_two
         | exact absurd h2 zmod_one_ne_two
         | exact absurd h2.symm zmod_one_ne_two)

/-- Explicit `SimpleDualBoundary` of perimeter `8` for the nonrectangular three-site L-shape
`czxLShape = {(0, 0), (1, 0), (0, 1)}` on every torus with `width, height ≥ 3`, exercising
convex corners, straight edges, and the concave corner at plaquette `(1, 1)`. -/
def czxLShapeSimpleDualBoundary :
    SimpleDualBoundary (czxLShape (width := width) (height := height)) 8 where
  edgeEquiv := Equiv.ofBijective
    (fun i ↦ ⟨czxLShapeEdge i, czxLShapeEdge_isBoundary i⟩)
    ⟨fun i j h ↦ czxLShapeEdge_injective (congrArg Subtype.val h),
      fun e ↦ by
        obtain ⟨i, hi⟩ := czxLShapeEdge_surjective e
        exact ⟨i, Subtype.ext hi⟩⟩
  plaquette := ⟨czxLShapePlaquette, czxLShapePlaquette_injective⟩
  tail_eq i := by
    change czxBoundaryTailPlaquette czxLShape (czxLShapeEdge i) = czxLShapePlaquette i
    fin_cases i <;>
      simp [czxLShapeEdge, czxLShapePlaquette, czxLShape, one_add_one_eq_two, zmod_neg_one_ne_one]
  head_eq i := by
    change czxBoundaryHeadPlaquette czxLShape (czxLShapeEdge i) = czxLShapePlaquette (i + 1)
    fin_cases i <;>
      simp [czxLShapeEdge, czxLShapePlaquette, czxLShape, one_add_one_eq_two, zmod_neg_one_ne_one]

/-- Instantiation of the anomalous boundary MPU theorem on the nonrectangular L-shape
`czxLShape`: the physical on-site CZX symmetry acts on the `2 ^ 8`-dimensional reduced-density
support as the 4-site blocked generator of `czxBoundaryFamily`. -/
theorem regionPhysicalProductMatrix_czxLShape_czxBoundaryFamily :
    regionPhysicalProductMatrix (czxLShape (width := width) (height := height))
        (fun _ ↦ czxOnSite) *
      (czxLShapeSimpleDualBoundary (width := width) (height := height)).boundaryMatrix =
    (czxLShapeSimpleDualBoundary (width := width) (height := height)).boundaryMatrix *
      Matrix.reindex (czxBoundaryPairing 4 8 (by norm_num))
        (czxBoundaryPairing 4 8 (by norm_num))
        (mpo (czxBoundaryFamily.tensor orderTwoGen) 4) :=
  SimpleDualBoundary.regionPhysicalProductMatrix_boundaryMatrix_czxBoundaryFamily
    (czxLShapeSimpleDualBoundary (width := width) (height := height))

end TNLean.PEPS
