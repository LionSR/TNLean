/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Injectivity.Normal.NormalBlocking
public import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Data.Nat.Cast.Order.Ring

/-!
# Translated edge blockings in the normal PEPS proof

This file places the red, blue and complementary blocks of the edge-blocking picture of the
normal square-lattice proof around the horizontal and vertical edges of the finite square
lattice, with the corner of the picture as a parameter.

## References

* [Molnár, Garre-Rubio, Pérez-García, Schuch, Cirac, *Normal projected
  entangled pair states generating the same state*, arXiv:1804.04964,
  Section 3, Theorem 3]
-/

@[expose] public section

open ManyBody (Edge IsHorizontalSquareLatticeEdge IsVerticalSquareLatticeEdge SquareLatticeVertex
  squareLatticeGraph squareLatticeHorizontalNeighbor squareLatticeRightEdge squareLatticeUpEdge
  squareLatticeVerticalNeighbor)

namespace TNLean.PEPS

/-! ### Translated horizontal edge blockings -/

/-- A translated horizontal edge in the coordinate frame of the normal
edge-blocking picture.

Source: arXiv:1804.04964, Section 3, proof of Theorem 3, lines 1475--1500,
where the horizontal edge-blocking picture is translated around the finite
square lattice. -/
def normalSquareHorizontalTranslatedEdge {width height : ℕ} (xStart yStart : ℕ)
    (hx : xStart + 3 ≤ width) (hy : yStart + 3 ≤ height) :
    Edge (squareLatticeGraph width height) where
  val :=
    (((⟨xStart + 1, by omega⟩ : Fin width), (⟨yStart + 2, by omega⟩ : Fin height)),
      ((⟨xStart + 2, by omega⟩ : Fin width), (⟨yStart + 2, by omega⟩ : Fin height)))
  property := by
    constructor
    · change toLex
        (((⟨xStart + 1, by omega⟩ : Fin width),
          (⟨yStart + 2, by omega⟩ : Fin height)) :
            SquareLatticeVertex width height) <
        toLex (((⟨xStart + 2, by omega⟩ : Fin width),
          (⟨yStart + 2, by omega⟩ : Fin height)) :
            SquareLatticeVertex width height)
      rw [Prod.Lex.toLex_lt_toLex]
      simp
    · exact Or.inl ⟨rfl, Or.inl (by simp)⟩

/-- The red block around a translated horizontal edge. -/
abbrev normalSquareHorizontalTranslatedEdgeRed {width height : ℕ}
    (xStart yStart : ℕ) : Finset (SquareLatticeVertex width height) :=
  normalSquareRegionTVerticalBlock xStart yStart

/-- The blue block around a translated horizontal edge. -/
abbrev normalSquareHorizontalTranslatedEdgeBlue {width height : ℕ}
    (xStart yStart : ℕ) : Finset (SquareLatticeVertex width height) :=
  normalSquareRegionTHorizontalBlock xStart yStart

/-- The complementary block around a translated horizontal edge. -/
abbrev normalSquareHorizontalTranslatedEdgeComplement {width height : ℕ}
    (xStart yStart : ℕ) : Finset (SquareLatticeVertex width height) :=
  normalSquareEdgeComplementRegion xStart yStart

/-- A translated horizontal edge is horizontal in the square-lattice graph.

Source: arXiv:1804.04964, Section 3, proof of Theorem 3, lines 1475--1500. -/
theorem normalSquareHorizontalTranslatedEdge_isHorizontal {width height : ℕ}
    {xStart yStart : ℕ} (hx : xStart + 3 ≤ width) (hy : yStart + 3 ≤ height) :
    IsHorizontalSquareLatticeEdge
      (normalSquareHorizontalTranslatedEdge xStart yStart hx hy) := by
  change squareLatticeHorizontalNeighbor
    (normalSquareHorizontalTranslatedEdge xStart yStart hx hy).val.1
    (normalSquareHorizontalTranslatedEdge xStart yStart hx hy).val.2
  simp [normalSquareHorizontalTranslatedEdge, squareLatticeHorizontalNeighbor]

/-- The translated horizontal edge is the coordinate right edge at the
corresponding lattice position.

Source: arXiv:1804.04964, Section 3, proof of Theorem 3, lines 1475--1500. -/
theorem normalSquareHorizontalTranslatedEdge_eq_rightEdge {width height : ℕ}
    {xStart yStart : ℕ} (hx : xStart + 3 ≤ width) (hy : yStart + 3 ≤ height) :
    normalSquareHorizontalTranslatedEdge xStart yStart hx hy =
      squareLatticeRightEdge (xStart + 1) (yStart + 2) (by omega) (by omega) := by
  rfl

/-- A translated horizontal edge has red/blue/complement blocking data once
the translated complementary block is known to be injective.

This is the coordinate-local form of the horizontal edge blocking before a
global choice of translated windows around every edge is made.

Source: arXiv:1804.04964, Section 3, proof of Theorem 3, lines 1475--1500. -/
def normalSquareHorizontalTranslatedEdge_blockingDatum
    {width height : ℕ} {κ : RegionInjectivityData (SquareLatticeVertex width height)}
    {xStart yStart : ℕ}
    (h : NormalSquareLatticeRectangleInjectivityHypotheses κ)
    (hx : xStart + 5 ≤ width) (hy : yStart + 5 ≤ height)
    (hComplement :
      κ.IsInjective (normalSquareHorizontalTranslatedEdgeComplement xStart yStart)) :
    NormalEdgeBlockingData κ (squareLatticeGraph width height)
      (normalSquareHorizontalTranslatedEdge xStart yStart (by omega) (by omega)) where
  red := normalSquareHorizontalTranslatedEdgeRed xStart yStart
  blue := normalSquareHorizontalTranslatedEdgeBlue xStart yStart
  complement := normalSquareHorizontalTranslatedEdgeComplement xStart yStart
  left_mem_red := by
    simp [normalSquareHorizontalTranslatedEdge, normalSquareHorizontalTranslatedEdgeRed,
      normalSquareRegionTVerticalBlock]
  right_mem_blue := by
    simp [normalSquareHorizontalTranslatedEdge, normalSquareHorizontalTranslatedEdgeBlue,
      normalSquareRegionTHorizontalBlock]
  red_injective := h.tVerticalBlock_injective hx hy
  blue_injective := h.tHorizontalBlock_injective hx hy
  complement_injective := hComplement
  red_disjoint_blue := normalSquareRegionTVerticalBlock_disjoint_horizontalBlock xStart yStart
  red_disjoint_complement := by
    rw [Finset.disjoint_left]
    intro v hvRed hvComplement
    rw [mem_normalSquareEdgeComplementRegion] at hvComplement
    exact hvComplement (by simp [normalSquareRegionTHole, hvRed])
  blue_disjoint_complement := by
    rw [Finset.disjoint_left]
    intro v hvBlue hvComplement
    rw [mem_normalSquareEdgeComplementRegion] at hvComplement
    exact hvComplement (by simp [normalSquareRegionTHole, hvBlue])
  cover_univ := by
    have hCover :=
      normalSquareEdgeComplementRegion_union_verticalBlock_union_horizontalBlock
        (width := width) (height := height) xStart yStart
    simpa [normalSquareHorizontalTranslatedEdgeRed, normalSquareHorizontalTranslatedEdgeBlue,
      normalSquareHorizontalTranslatedEdgeComplement, Finset.union_assoc,
      Finset.union_left_comm, Finset.union_comm] using hCover

/-! ### Translated vertical edge blockings -/

/-- A translated vertical edge in the coordinate frame of the normal
edge-blocking picture.

Source: arXiv:1804.04964, Section 3, proof of Theorem 3, lines 1475--1500,
where the vertical edge-blocking picture is translated around the finite
square lattice. -/
def normalSquareVerticalTranslatedEdge {width height : ℕ} (xStart yStart : ℕ)
    (hx : xStart + 3 ≤ width) (hy : yStart + 3 ≤ height) :
    Edge (squareLatticeGraph width height) where
  val :=
    (((⟨xStart + 2, by omega⟩ : Fin width), (⟨yStart + 1, by omega⟩ : Fin height)),
      ((⟨xStart + 2, by omega⟩ : Fin width), (⟨yStart + 2, by omega⟩ : Fin height)))
  property := by
    constructor
    · change toLex
        (((⟨xStart + 2, by omega⟩ : Fin width),
          (⟨yStart + 1, by omega⟩ : Fin height)) :
            SquareLatticeVertex width height) <
        toLex (((⟨xStart + 2, by omega⟩ : Fin width),
          (⟨yStart + 2, by omega⟩ : Fin height)) :
            SquareLatticeVertex width height)
      rw [Prod.Lex.toLex_lt_toLex]
      exact Or.inr ⟨rfl, by simp⟩
    · exact Or.inr ⟨rfl, Or.inl (by simp)⟩

/-- The red block around a translated vertical edge. -/
abbrev normalSquareVerticalTranslatedEdgeRed {width height : ℕ}
    (xStart yStart : ℕ) : Finset (SquareLatticeVertex width height) :=
  squareLatticeContiguousRectangle (xStart + 2) yStart 3 2

/-- The blue block around a translated vertical edge. -/
abbrev normalSquareVerticalTranslatedEdgeBlue {width height : ℕ}
    (xStart yStart : ℕ) : Finset (SquareLatticeVertex width height) :=
  squareLatticeContiguousRectangle (xStart + 1) (yStart + 2) 2 3

/-- The complementary block around a translated vertical edge. -/
abbrev normalSquareVerticalTranslatedEdgeComplement {width height : ℕ}
    (xStart yStart : ℕ) : Finset (SquareLatticeVertex width height) :=
  normalSquareVerticalEdgeComplementRegion xStart yStart

/-- A translated vertical edge is vertical in the square-lattice graph.

Source: arXiv:1804.04964, Section 3, proof of Theorem 3, lines 1475--1500. -/
theorem normalSquareVerticalTranslatedEdge_isVertical {width height : ℕ}
    {xStart yStart : ℕ} (hx : xStart + 3 ≤ width) (hy : yStart + 3 ≤ height) :
    IsVerticalSquareLatticeEdge
      (normalSquareVerticalTranslatedEdge xStart yStart hx hy) := by
  change squareLatticeVerticalNeighbor
    (normalSquareVerticalTranslatedEdge xStart yStart hx hy).val.1
    (normalSquareVerticalTranslatedEdge xStart yStart hx hy).val.2
  simp [normalSquareVerticalTranslatedEdge, squareLatticeVerticalNeighbor]

/-- The translated vertical edge is the coordinate upward edge at the
corresponding lattice position.

Source: arXiv:1804.04964, Section 3, proof of Theorem 3, lines 1475--1500. -/
theorem normalSquareVerticalTranslatedEdge_eq_upEdge {width height : ℕ}
    {xStart yStart : ℕ} (hx : xStart + 3 ≤ width) (hy : yStart + 3 ≤ height) :
    normalSquareVerticalTranslatedEdge xStart yStart hx hy =
      squareLatticeUpEdge (xStart + 2) (yStart + 1) (by omega) (by omega) := by
  rfl

/-- A translated vertical edge has red/blue/complement blocking data once the
translated complementary block is known to be injective.

This is the coordinate-local vertical counterpart of
`normalSquareHorizontalTranslatedEdge_blockingDatum`.

Source: arXiv:1804.04964, Section 3, proof of Theorem 3, lines 1475--1500. -/
def normalSquareVerticalTranslatedEdge_blockingDatum
    {width height : ℕ} {κ : RegionInjectivityData (SquareLatticeVertex width height)}
    {xStart yStart : ℕ}
    (h : NormalSquareLatticeRectangleInjectivityHypotheses κ)
    (hx : xStart + 5 ≤ width) (hy : yStart + 5 ≤ height)
    (hComplement :
      κ.IsInjective (normalSquareVerticalTranslatedEdgeComplement xStart yStart)) :
    NormalEdgeBlockingData κ (squareLatticeGraph width height)
      (normalSquareVerticalTranslatedEdge xStart yStart (by omega) (by omega)) where
  red := normalSquareVerticalTranslatedEdgeRed xStart yStart
  blue := normalSquareVerticalTranslatedEdgeBlue xStart yStart
  complement := normalSquareVerticalTranslatedEdgeComplement xStart yStart
  left_mem_red := by
    simp [normalSquareVerticalTranslatedEdge, normalSquareVerticalTranslatedEdgeRed]
  right_mem_blue := by
    simp [normalSquareVerticalTranslatedEdge, normalSquareVerticalTranslatedEdgeBlue]
  red_injective := h.rect32_injective (by omega) (by omega)
  blue_injective := h.rect23_injective (by omega) (by omega)
  complement_injective := hComplement
  red_disjoint_blue := by
    rw [Finset.disjoint_left]
    intro v hvRed hvBlue
    rw [mem_squareLatticeContiguousRectangle] at hvRed hvBlue
    omega
  red_disjoint_complement := by
    rw [Finset.disjoint_left]
    intro v hvRed hvComplement
    rw [normalSquareVerticalTranslatedEdgeComplement,
      normalSquareVerticalEdgeComplementRegion, mem_regionComplement] at hvComplement
    exact hvComplement (Finset.mem_union.mpr (Or.inl hvRed))
  blue_disjoint_complement := by
    rw [Finset.disjoint_left]
    intro v hvBlue hvComplement
    rw [normalSquareVerticalTranslatedEdgeComplement,
      normalSquareVerticalEdgeComplementRegion, mem_regionComplement] at hvComplement
    exact hvComplement (Finset.mem_union.mpr (Or.inr hvBlue))
  cover_univ := by
    ext v
    simp [normalSquareVerticalTranslatedEdgeComplement, normalSquareVerticalEdgeComplementRegion,
      normalSquareVerticalTranslatedEdgeRed, normalSquareVerticalTranslatedEdgeBlue,
      regionComplement]

/-! ### Coordinate edges with margins -/

/-- A coordinate right edge with the required margins is the translated
horizontal edge whose frame starts at \((x-1,y-2)\).

Source: arXiv:1804.04964, Section 3, proof of Theorem 3, lines 1475--1500. -/
theorem normalSquareHorizontalTranslatedEdge_sub_eq_rightEdge
    {width height : ℕ} {x y : ℕ}
    (hxLeft : 1 ≤ x) (hxRight : x + 4 ≤ width)
    (hyBottom : 2 ≤ y) (hyTop : y + 3 ≤ height) :
    normalSquareHorizontalTranslatedEdge
        (width := width) (height := height) (x - 1) (y - 2)
        (by omega) (by omega) =
      squareLatticeRightEdge (width := width) (height := height)
        x y (by omega) (by omega) := by
  ext <;> simp [normalSquareHorizontalTranslatedEdge, squareLatticeRightEdge]
  all_goals omega

/-- A coordinate upward edge with the required margins is the translated
vertical edge whose frame starts at \((x-2,y-1)\).

Source: arXiv:1804.04964, Section 3, proof of Theorem 3, lines 1475--1500. -/
theorem normalSquareVerticalTranslatedEdge_sub_eq_upEdge
    {width height : ℕ} {x y : ℕ}
    (hxLeft : 2 ≤ x) (hxRight : x + 3 ≤ width)
    (hyBottom : 1 ≤ y) (hyTop : y + 4 ≤ height) :
    normalSquareVerticalTranslatedEdge
        (width := width) (height := height) (x - 2) (y - 1)
        (by omega) (by omega) =
      squareLatticeUpEdge (width := width) (height := height)
        x y (by omega) (by omega) := by
  ext <;> simp [normalSquareVerticalTranslatedEdge, squareLatticeUpEdge]
  all_goals omega

end TNLean.PEPS
