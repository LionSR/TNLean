/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.PEPS.Injectivity.Normal.NormalEdgeBlockingTranslated
import TNLean.PEPS.Injectivity.Normal.NormalRectangleTiling

/-!
# Edge blocking at interior edges

Around every edge of the square lattice that is far enough from the boundary, this file
constructs the red/blue/complement blocking of the normal PEPS proof from rectangular
injectivity and union closure alone. The injectivity of the complementary block comes from
`TNLean.PEPS.Injectivity.Normal.NormalRectangleTiling`. Edges near the boundary of an open
lattice are outside the scope; see `docs/paper-gaps/peps_normal_ft_section3_route.tex`,
Section "Remaining mathematical obligations".

## References

* [Molnár, Garre-Rubio, Pérez-García, Schuch, Cirac, *Normal projected
  entangled pair states generating the same state*, arXiv:1804.04964,
  Section 3, Theorem 3, lines 1449--1500 of
  `Papers/1804.04964/paper_normal.tex`](https://arxiv.org/abs/1804.04964)
-/

open ManyBody (Edge IsHorizontalSquareLatticeEdge IsVerticalSquareLatticeEdge SquareLatticeVertex
  horizontalSquareLatticeEdge_eq_rightEdge squareLatticeEdge_horizontal_or_vertical
  squareLatticeEdge_not_horizontal_and_vertical squareLatticeGraph squareLatticeRightEdge
  squareLatticeUpEdge verticalSquareLatticeEdge_eq_upEdge)

namespace TNLean
namespace PEPS

variable {width height : ℕ}
variable {κ : RegionInjectivityData (SquareLatticeVertex width height)}

/-! ### Translated horizontal edge blocking -/

/-- A translated horizontal edge in the interior has red/blue/complement blocking data.

The frame offset `(xStart, yStart)` must have
two rows and columns of margin below and to the left and eight rows and columns
of total room, so the removed L-shape is surrounded on every side.

Source: arXiv:1804.04964, Section 3, proof of Theorem 3, lines 1449--1500 of
`Papers/1804.04964/paper_normal.tex`. -/
def normalSquareHorizontalTranslatedEdge_blockingDatum_interior
    {xStart yStart : ℕ}
    (h : NormalSquareLatticeRectangleInjectivityHypotheses κ)
    (hUnion : RegionInjectivityUnionClosure κ)
    (hx0 : 2 ≤ xStart) (hy0 : 2 ≤ yStart)
    (hxw : xStart + 8 ≤ width) (hyh : yStart + 8 ≤ height) :
    NormalEdgeBlockingData κ (squareLatticeGraph width height)
      (normalSquareHorizontalTranslatedEdge xStart yStart (by omega) (by omega)) :=
  normalSquareHorizontalTranslatedEdge_blockingDatum h (by omega) (by omega)
    (h.interiorEdgeComplement_injective hUnion hx0 hy0 hxw hyh)

/-! ### Translated vertical edge blocking -/

/-- A translated vertical edge in the interior has red/blue/complement blocking data.

This is the rotated counterpart of
`normalSquareHorizontalTranslatedEdge_blockingDatum_interior`.

Source: arXiv:1804.04964, Section 3, proof of Theorem 3, lines 1449--1500 of
`Papers/1804.04964/paper_normal.tex`. -/
def normalSquareVerticalTranslatedEdge_blockingDatum_interior
    {xStart yStart : ℕ}
    (h : NormalSquareLatticeRectangleInjectivityHypotheses κ)
    (hUnion : RegionInjectivityUnionClosure κ)
    (hx0 : 2 ≤ xStart) (hy0 : 2 ≤ yStart)
    (hxw : xStart + 8 ≤ width) (hyh : yStart + 8 ≤ height) :
    NormalEdgeBlockingData κ (squareLatticeGraph width height)
      (normalSquareVerticalTranslatedEdge xStart yStart (by omega) (by omega)) :=
  normalSquareVerticalTranslatedEdge_blockingDatum h (by omega) (by omega)
    (h.interiorVerticalEdgeComplement_injective hUnion hx0 hy0 hxw hyh)

/-! ### Interior margin predicates and coordinate-edge data -/

/-- The interior horizontal margins of a coordinate right edge.

The right edge at `(x, y)` is placed by the translated frame at `(x-1, y-2)`, which
needs two rows and columns of margin below and to the left and eight rows and columns of
total room.

Source: arXiv:1804.04964, Section 3, proof of Theorem 3, lines 1449--1500 of
`Papers/1804.04964/paper_normal.tex`. -/
def IsNormalSquareHorizontalEdgeInteriorMargins (width height x y : ℕ) : Prop :=
  3 ≤ x ∧ x + 7 ≤ width ∧ 4 ≤ y ∧ y + 6 ≤ height

/-- The interior vertical margins of a coordinate upward edge.

The upward edge at `(x, y)` is placed by the translated frame at `(x-2, y-1)`.

Source: arXiv:1804.04964, Section 3, proof of Theorem 3, lines 1449--1500 of
`Papers/1804.04964/paper_normal.tex`. -/
def IsNormalSquareVerticalEdgeInteriorMargins (width height x y : ℕ) : Prop :=
  4 ≤ x ∧ x + 6 ≤ width ∧ 3 ≤ y ∧ y + 7 ≤ height

/-- A coordinate right edge with interior margins has blocking data.

Source: arXiv:1804.04964, Section 3, proof of Theorem 3, lines 1449--1500 of
`Papers/1804.04964/paper_normal.tex`. -/
def squareLatticeRightEdge_blockingDatum_interior
    {x y : ℕ}
    (h : NormalSquareLatticeRectangleInjectivityHypotheses κ)
    (hUnion : RegionInjectivityUnionClosure κ)
    (hMargins : IsNormalSquareHorizontalEdgeInteriorMargins width height x y) :
    NormalEdgeBlockingData κ (squareLatticeGraph width height)
      (squareLatticeRightEdge (width := width) (height := height)
        x y (by rcases hMargins with ⟨_, hxR, _, _⟩; omega)
              (by rcases hMargins with ⟨_, _, _, hyT⟩; omega)) := by
  obtain ⟨hxL, hxR, hyB, hyT⟩ := hMargins
  rw [← normalSquareHorizontalTranslatedEdge_sub_eq_rightEdge
    (by omega) (by omega) (by omega) (by omega)]
  exact normalSquareHorizontalTranslatedEdge_blockingDatum_interior h hUnion
    (by omega) (by omega) (by omega) (by omega)

/-- A coordinate upward edge with interior margins has blocking data.

Source: arXiv:1804.04964, Section 3, proof of Theorem 3, lines 1449--1500 of
`Papers/1804.04964/paper_normal.tex`. -/
def squareLatticeUpEdge_blockingDatum_interior
    {x y : ℕ}
    (h : NormalSquareLatticeRectangleInjectivityHypotheses κ)
    (hUnion : RegionInjectivityUnionClosure κ)
    (hMargins : IsNormalSquareVerticalEdgeInteriorMargins width height x y) :
    NormalEdgeBlockingData κ (squareLatticeGraph width height)
      (squareLatticeUpEdge (width := width) (height := height)
        x y (by rcases hMargins with ⟨_, hxR, _, _⟩; omega)
              (by rcases hMargins with ⟨_, _, _, hyT⟩; omega)) := by
  obtain ⟨hxL, hxR, hyB, hyT⟩ := hMargins
  rw [← normalSquareVerticalTranslatedEdge_sub_eq_upEdge
    (by omega) (by omega) (by omega) (by omega)]
  exact normalSquareVerticalTranslatedEdge_blockingDatum_interior h hUnion
    (by omega) (by omega) (by omega) (by omega)

/-! ### Red-region projection of the translated interior blocking datum

The translated interior blocking datum at a horizontal edge carries the coordinate
red region of the translated edge blocking, independent of the region-injectivity
predicate `κ`.  This projection lemma exposes that region syntactically so the
single-crossing geometry applies without unfolding the full datum. -/

@[simp] theorem normalSquareHorizontalTranslatedEdge_blockingDatum_interior_red
    {xStart yStart : ℕ}
    (h : NormalSquareLatticeRectangleInjectivityHypotheses κ)
    (hUnion : RegionInjectivityUnionClosure κ)
    (hx0 : 2 ≤ xStart) (hy0 : 2 ≤ yStart)
    (hxw : xStart + 8 ≤ width) (hyh : yStart + 8 ≤ height) :
    (normalSquareHorizontalTranslatedEdge_blockingDatum_interior h hUnion hx0 hy0 hxw hyh).red =
      normalSquareHorizontalTranslatedEdgeRed xStart yStart := rfl

/-! ### Interior blocking data at arbitrary oriented edges -/

/-- A horizontal square-lattice edge with interior margins has blocking data.

Source: arXiv:1804.04964, Section 3, proof of Theorem 3, lines 1449--1500 of
`Papers/1804.04964/paper_normal.tex`. -/
def horizontalSquareLatticeEdge_blockingDatum_interior
    (e : Edge (squareLatticeGraph width height))
    (hEdge : IsHorizontalSquareLatticeEdge e)
    (h : NormalSquareLatticeRectangleInjectivityHypotheses κ)
    (hUnion : RegionInjectivityUnionClosure κ)
    (hMargins :
      IsNormalSquareHorizontalEdgeInteriorMargins width height e.val.1.1.val e.val.1.2.val) :
    NormalEdgeBlockingData κ (squareLatticeGraph width height) e := by
  rw [horizontalSquareLatticeEdge_eq_rightEdge e hEdge]
  exact squareLatticeRightEdge_blockingDatum_interior h hUnion hMargins

/-- A vertical square-lattice edge with interior margins has blocking data.

Source: arXiv:1804.04964, Section 3, proof of Theorem 3, lines 1449--1500 of
`Papers/1804.04964/paper_normal.tex`. -/
def verticalSquareLatticeEdge_blockingDatum_interior
    (e : Edge (squareLatticeGraph width height))
    (hEdge : IsVerticalSquareLatticeEdge e)
    (h : NormalSquareLatticeRectangleInjectivityHypotheses κ)
    (hUnion : RegionInjectivityUnionClosure κ)
    (hMargins :
      IsNormalSquareVerticalEdgeInteriorMargins width height e.val.1.1.val e.val.1.2.val) :
    NormalEdgeBlockingData κ (squareLatticeGraph width height) e := by
  rw [verticalSquareLatticeEdge_eq_upEdge e hEdge]
  exact squareLatticeUpEdge_blockingDatum_interior h hUnion hMargins

/-! ### Interior data at an arbitrary edge -/

/-- An edge in the interior: either horizontal with interior horizontal margins or
vertical with interior vertical margins.

Source: arXiv:1804.04964, Section 3, proof of Theorem 3, lines 1449--1500 of
`Papers/1804.04964/paper_normal.tex`. -/
inductive NormalSquareInteriorEdgeDatum {width height : ℕ}
    (e : Edge (squareLatticeGraph width height)) : Prop
  | horizontal
      (hEdge : IsHorizontalSquareLatticeEdge e)
      (hMargins :
        IsNormalSquareHorizontalEdgeInteriorMargins width height e.val.1.1.val e.val.1.2.val)
  | vertical
      (hEdge : IsVerticalSquareLatticeEdge e)
      (hMargins :
        IsNormalSquareVerticalEdgeInteriorMargins width height e.val.1.1.val e.val.1.2.val)

/-- An interior edge has one-edge blocking data.

Source: arXiv:1804.04964, Section 3, proof of Theorem 3, lines 1449--1500 of
`Papers/1804.04964/paper_normal.tex`. -/
noncomputable def NormalSquareInteriorEdgeDatum.blockingDatum
    {e : Edge (squareLatticeGraph width height)}
    (h : NormalSquareLatticeRectangleInjectivityHypotheses κ)
    (hUnion : RegionInjectivityUnionClosure κ)
    (datum : NormalSquareInteriorEdgeDatum e) :
    NormalEdgeBlockingData κ (squareLatticeGraph width height) e := by
  by_cases hHor : IsHorizontalSquareLatticeEdge e
  · refine horizontalSquareLatticeEdge_blockingDatum_interior e hHor h hUnion ?_
    rcases datum with ⟨_, hMargins⟩ | ⟨hVer, _⟩
    · exact hMargins
    · exact absurd ⟨hHor, hVer⟩ (squareLatticeEdge_not_horizontal_and_vertical e)
  · have hVer : IsVerticalSquareLatticeEdge e :=
      (squareLatticeEdge_horizontal_or_vertical e).resolve_left hHor
    refine verticalSquareLatticeEdge_blockingDatum_interior e hVer h hUnion ?_
    rcases datum with ⟨hHor', _⟩ | ⟨_, hMargins⟩
    · exact absurd hHor' hHor
    · exact hMargins

end PEPS
end TNLean
