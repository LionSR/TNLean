/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.PEPS.Injectivity.Normal.NormalEdgeComplementCover
import QICLean.ManyBody.Sites.Lattice.Square
import TNLean.PEPS.Injectivity.Normal.NormalBlocking

/-!
# Coordinate edge blockings in the normal PEPS proof

This file records the normalized coordinate edge blocking used in the proof of
the normal square-lattice PEPS theorem.

## References

* [Molnár, Garre-Rubio, Pérez-García, Schuch, Cirac, *Normal projected
  entangled pair states generating the same state*, arXiv:1804.04964,
  Section 3, Theorem 3]
-/

open ManyBody (Edge IsHorizontalSquareLatticeEdge IsVerticalSquareLatticeEdge SquareLatticeVertex
  squareLatticeGraph squareLatticeGraph_adj_right squareLatticeGraph_adj_up
  squareLatticeHorizontalNeighbor squareLatticeVerticalNeighbor)

namespace TNLean
namespace PEPS

/-- The distinguished horizontal edge in the normalized $5\times7$ frame.

Source: arXiv:1804.04964, Section 3, proof of Theorem 3, lines 1475--1500,
where the proof blocks the tensor network around a horizontal edge. -/
def normalSquareHorizontalEdge : Edge (squareLatticeGraph 5 7) where
  val :=
    (((⟨1, by decide⟩ : Fin 5), (⟨2, by decide⟩ : Fin 7)),
      ((⟨2, by decide⟩ : Fin 5), (⟨2, by decide⟩ : Fin 7)))
  property := by
    constructor
    · change toLex
        (((⟨1, by decide⟩ : Fin 5), (⟨2, by decide⟩ : Fin 7)) :
          SquareLatticeVertex 5 7) <
        toLex (((⟨2, by decide⟩ : Fin 5), (⟨2, by decide⟩ : Fin 7)) :
          SquareLatticeVertex 5 7)
      rw [Prod.Lex.toLex_lt_toLex]
      exact Or.inl (by decide)
    · exact squareLatticeGraph_adj_right (⟨1, by decide⟩ : Fin 5)
        (⟨2, by decide⟩ : Fin 7) (by decide)

/-- The distinguished normalized horizontal edge is horizontal in the
square-lattice graph.

Source: arXiv:1804.04964, Section 3, proof of Theorem 3, lines 1475--1500,
where the edge blocking is applied separately to horizontal and vertical
edges. -/
theorem normalSquareHorizontalEdge_isHorizontal :
    IsHorizontalSquareLatticeEdge normalSquareHorizontalEdge := by
  change squareLatticeHorizontalNeighbor normalSquareHorizontalEdge.val.1
    normalSquareHorizontalEdge.val.2
  simp [normalSquareHorizontalEdge, squareLatticeHorizontalNeighbor]

/-- The red block around the normalized horizontal edge. -/
abbrev normalSquareHorizontalEdgeRed : Finset (SquareLatticeVertex 5 7) :=
  normalSquareRegionTVerticalBlock 0 0

/-- The blue block around the normalized horizontal edge. -/
abbrev normalSquareHorizontalEdgeBlue : Finset (SquareLatticeVertex 5 7) :=
  normalSquareRegionTHorizontalBlock 0 0

/-- The complementary block around the normalized horizontal edge. -/
abbrev normalSquareHorizontalEdgeComplement : Finset (SquareLatticeVertex 5 7) :=
  normalSquareEdgeComplementRegion 0 0

/-- The normalized horizontal edge has the red/blue/complement blocking data
used in the proof of the normal square-lattice theorem.

This definition records the set-theoretic and injectivity facts for the concrete
horizontal-edge blocking as one `NormalEdgeBlockingData` value. The source
comparison and every-edge elimination plan are recorded in
`docs/paper-gaps/peps_normal_ft_section3_route.tex`, Section "Remaining
mathematical obligations".

Source: arXiv:1804.04964, Section 3, proof of Theorem 3, lines 1475--1500. -/
def normalSquareHorizontalEdge_blockingDatum
    {κ : RegionInjectivityData (SquareLatticeVertex 5 7)}
    (h : NormalSquareLatticeRectangleInjectivityHypotheses κ)
    (hUnion : RegionInjectivityUnionClosure κ)
    (hT : κ.IsInjective (normalSquareRegionT (width := 5) (height := 7) 0 0)) :
    NormalEdgeBlockingData κ (squareLatticeGraph 5 7) normalSquareHorizontalEdge where
  red := normalSquareHorizontalEdgeRed
  blue := normalSquareHorizontalEdgeBlue
  complement := normalSquareHorizontalEdgeComplement
  left_mem_red := by
    simp [normalSquareHorizontalEdge, normalSquareHorizontalEdgeRed,
      normalSquareRegionTVerticalBlock]
  right_mem_blue := by
    simp [normalSquareHorizontalEdge, normalSquareHorizontalEdgeBlue,
      normalSquareRegionTHorizontalBlock]
  red_injective := h.tVerticalBlock_injective (by omega) (by omega)
  blue_injective := h.tHorizontalBlock_injective (by omega) (by omega)
  complement_injective := h.topCollar_injective hUnion hT
  red_disjoint_blue := normalSquareRegionTVerticalBlock_disjoint_horizontalBlock 0 0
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
        (width := 5) (height := 7) 0 0
    simpa [normalSquareHorizontalEdgeRed, normalSquareHorizontalEdgeBlue,
      normalSquareHorizontalEdgeComplement, Finset.union_assoc, Finset.union_left_comm,
      Finset.union_comm] using hCover

/-- The normalized horizontal edge has the red/blue/complement blocking used in
the proof of the normal square-lattice theorem.

This is the tuple form of `normalSquareHorizontalEdge_blockingDatum`, kept for
downstream arguments that use the individual conclusions directly.

Source: arXiv:1804.04964, Section 3, proof of Theorem 3, lines 1475--1500. -/
theorem normalSquareHorizontalEdge_blockingData
    {κ : RegionInjectivityData (SquareLatticeVertex 5 7)}
    (h : NormalSquareLatticeRectangleInjectivityHypotheses κ)
    (hUnion : RegionInjectivityUnionClosure κ)
    (hT : κ.IsInjective (normalSquareRegionT (width := 5) (height := 7) 0 0)) :
    normalSquareHorizontalEdge.val.1 ∈ normalSquareHorizontalEdgeRed ∧
      normalSquareHorizontalEdge.val.2 ∈ normalSquareHorizontalEdgeBlue ∧
      κ.IsInjective normalSquareHorizontalEdgeRed ∧
      κ.IsInjective normalSquareHorizontalEdgeBlue ∧
      κ.IsInjective normalSquareHorizontalEdgeComplement ∧
      Disjoint normalSquareHorizontalEdgeRed normalSquareHorizontalEdgeBlue ∧
      Disjoint normalSquareHorizontalEdgeRed normalSquareHorizontalEdgeComplement ∧
      Disjoint normalSquareHorizontalEdgeBlue normalSquareHorizontalEdgeComplement ∧
      normalSquareHorizontalEdgeRed ∪ normalSquareHorizontalEdgeBlue ∪
          normalSquareHorizontalEdgeComplement =
        (Finset.univ : Finset (SquareLatticeVertex 5 7)) := by
  simpa [normalSquareHorizontalEdge_blockingDatum, normalSquareHorizontalEdgeRed,
    normalSquareHorizontalEdgeBlue, normalSquareHorizontalEdgeComplement] using
    (normalSquareHorizontalEdge_blockingDatum h hUnion hT).endpoint_injective_disjoint_cover

/-- The normalized horizontal edge has red/blue/complement blocking data once
the local $T$-region has a rectangular cover.

Source: arXiv:1804.04964, Section 3, proof of Theorem 3, lines 1430--1500. -/
theorem normalSquareHorizontalEdge_blockingData_of_TCover
    {κ : RegionInjectivityData (SquareLatticeVertex 5 7)}
    (h : NormalSquareLatticeRectangleInjectivityHypotheses κ)
    (hUnion : RegionInjectivityUnionClosure κ)
    (cover : NormalSquareRegionTRectangleCover (width := 5) (height := 7) 0 0) :
    normalSquareHorizontalEdge.val.1 ∈ normalSquareHorizontalEdgeRed ∧
      normalSquareHorizontalEdge.val.2 ∈ normalSquareHorizontalEdgeBlue ∧
      κ.IsInjective normalSquareHorizontalEdgeRed ∧
      κ.IsInjective normalSquareHorizontalEdgeBlue ∧
      κ.IsInjective normalSquareHorizontalEdgeComplement ∧
      Disjoint normalSquareHorizontalEdgeRed normalSquareHorizontalEdgeBlue ∧
      Disjoint normalSquareHorizontalEdgeRed normalSquareHorizontalEdgeComplement ∧
      Disjoint normalSquareHorizontalEdgeBlue normalSquareHorizontalEdgeComplement ∧
      normalSquareHorizontalEdgeRed ∪ normalSquareHorizontalEdgeBlue ∪
          normalSquareHorizontalEdgeComplement =
        (Finset.univ : Finset (SquareLatticeVertex 5 7)) :=
  normalSquareHorizontalEdge_blockingData h hUnion (h.regionT_injective_of_cover hUnion cover)

/-- The normalized horizontal edge supplies the three injective regions used in
the edge-blocked three-site chain.

Source: arXiv:1804.04964, Section 3, proof of Theorem 3, lines 1475--1500. -/
theorem normalSquareHorizontalEdge_injective_chain
    {κ : RegionInjectivityData (SquareLatticeVertex 5 7)}
    (h : NormalSquareLatticeRectangleInjectivityHypotheses κ)
    (hUnion : RegionInjectivityUnionClosure κ)
    (hT : κ.IsInjective (normalSquareRegionT (width := 5) (height := 7) 0 0)) :
    κ.IsInjective normalSquareHorizontalEdgeRed ∧
      κ.IsInjective normalSquareHorizontalEdgeBlue ∧
      κ.IsInjective normalSquareHorizontalEdgeComplement :=
  (normalSquareHorizontalEdge_blockingDatum h hUnion hT).injective_chain

/-- The normalized horizontal edge has red/blue/complement blocking data once
the local $T$-region has a rectangular cover.

Source: arXiv:1804.04964, Section 3, proof of Theorem 3, lines 1430--1500. -/
def normalSquareHorizontalEdge_blockingDatum_of_TCover
    {κ : RegionInjectivityData (SquareLatticeVertex 5 7)}
    (h : NormalSquareLatticeRectangleInjectivityHypotheses κ)
    (hUnion : RegionInjectivityUnionClosure κ)
    (cover : NormalSquareRegionTRectangleCover (width := 5) (height := 7) 0 0) :
    NormalEdgeBlockingData κ (squareLatticeGraph 5 7) normalSquareHorizontalEdge :=
  normalSquareHorizontalEdge_blockingDatum h hUnion
    (h.regionT_injective_of_cover hUnion cover)

/-- The normalized horizontal edge supplies the three injective regions once
the local $T$-region has a rectangular cover.

Source: arXiv:1804.04964, Section 3, proof of Theorem 3, lines 1430--1500. -/
theorem normalSquareHorizontalEdge_injective_chain_of_TCover
    {κ : RegionInjectivityData (SquareLatticeVertex 5 7)}
    (h : NormalSquareLatticeRectangleInjectivityHypotheses κ)
    (hUnion : RegionInjectivityUnionClosure κ)
    (cover : NormalSquareRegionTRectangleCover (width := 5) (height := 7) 0 0) :
    κ.IsInjective normalSquareHorizontalEdgeRed ∧
      κ.IsInjective normalSquareHorizontalEdgeBlue ∧
      κ.IsInjective normalSquareHorizontalEdgeComplement :=
  (normalSquareHorizontalEdge_blockingDatum_of_TCover h hUnion cover).injective_chain

/-- The distinguished vertical edge in the normalized $7\times5$ frame.

Source: arXiv:1804.04964, Section 3, proof of Theorem 3, lines 1475--1500,
where the proof says that vertical edges use the $7\times5$ counterpart of
the horizontal-edge blocking. -/
def normalSquareVerticalEdge : Edge (squareLatticeGraph 7 5) where
  val :=
    (((⟨2, by decide⟩ : Fin 7), (⟨1, by decide⟩ : Fin 5)),
      ((⟨2, by decide⟩ : Fin 7), (⟨2, by decide⟩ : Fin 5)))
  property := by
    constructor
    · change toLex
        (((⟨2, by decide⟩ : Fin 7), (⟨1, by decide⟩ : Fin 5)) :
          SquareLatticeVertex 7 5) <
        toLex (((⟨2, by decide⟩ : Fin 7), (⟨2, by decide⟩ : Fin 5)) :
          SquareLatticeVertex 7 5)
      rw [Prod.Lex.toLex_lt_toLex]
      exact Or.inr ⟨rfl, by decide⟩
    · exact squareLatticeGraph_adj_up (⟨2, by decide⟩ : Fin 7)
        (⟨1, by decide⟩ : Fin 5) (by decide)

/-- The distinguished normalized vertical edge is vertical in the
square-lattice graph.

Source: arXiv:1804.04964, Section 3, proof of Theorem 3, lines 1475--1500,
where the edge blocking is applied separately to horizontal and vertical
edges. -/
theorem normalSquareVerticalEdge_isVertical :
    IsVerticalSquareLatticeEdge normalSquareVerticalEdge := by
  change squareLatticeVerticalNeighbor normalSquareVerticalEdge.val.1
    normalSquareVerticalEdge.val.2
  simp [normalSquareVerticalEdge, squareLatticeVerticalNeighbor]

/-- The red block around the normalized vertical edge. -/
abbrev normalSquareVerticalEdgeRed : Finset (SquareLatticeVertex 7 5) :=
  squareLatticeContiguousRectangle 2 0 3 2

/-- The blue block around the normalized vertical edge. -/
abbrev normalSquareVerticalEdgeBlue : Finset (SquareLatticeVertex 7 5) :=
  squareLatticeContiguousRectangle 1 2 2 3

/-- The complementary block around the normalized vertical edge. -/
abbrev normalSquareVerticalEdgeComplement : Finset (SquareLatticeVertex 7 5) :=
  normalSquareVerticalEdgeComplementRegion (width := 7) (height := 5) 0 0

/-- The normalized vertical edge has the red/blue/complement blocking datum
used in the proof of the normal square-lattice theorem.

This definition records the set-theoretic facts for the vertical-edge blocking.
Injectivity of the complementary block is kept as an explicit hypothesis here.
The source comparison and finite-geometry elimination plan are recorded in
`docs/paper-gaps/peps_normal_ft_section3_route.tex`, Section "Remaining
mathematical obligations".

Source: arXiv:1804.04964, Section 3, proof of Theorem 3, lines 1475--1500. -/
def normalSquareVerticalEdge_blockingDatum
    {κ : RegionInjectivityData (SquareLatticeVertex 7 5)}
    (h : NormalSquareLatticeRectangleInjectivityHypotheses κ)
    (hComplement : κ.IsInjective normalSquareVerticalEdgeComplement) :
    NormalEdgeBlockingData κ (squareLatticeGraph 7 5) normalSquareVerticalEdge where
  red := normalSquareVerticalEdgeRed
  blue := normalSquareVerticalEdgeBlue
  complement := normalSquareVerticalEdgeComplement
  left_mem_red := by
    simp [normalSquareVerticalEdge, normalSquareVerticalEdgeRed]
  right_mem_blue := by
    simp [normalSquareVerticalEdge, normalSquareVerticalEdgeBlue]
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
    rw [normalSquareVerticalEdgeComplement,
      normalSquareVerticalEdgeComplementRegion, mem_regionComplement] at hvComplement
    exact hvComplement (Finset.mem_union.mpr (Or.inl hvRed))
  blue_disjoint_complement := by
    rw [Finset.disjoint_left]
    intro v hvBlue hvComplement
    rw [normalSquareVerticalEdgeComplement,
      normalSquareVerticalEdgeComplementRegion, mem_regionComplement] at hvComplement
    exact hvComplement (Finset.mem_union.mpr (Or.inr hvBlue))
  cover_univ := by
    ext v
    simp [normalSquareVerticalEdgeComplement, normalSquareVerticalEdgeComplementRegion,
      normalSquareVerticalEdgeRed, normalSquareVerticalEdgeBlue, regionComplement]

/-- The normalized vertical edge has the red/blue/complement blocking geometry
used in the proof of the normal square-lattice theorem.

This is the tuple form of `normalSquareVerticalEdge_blockingDatum`, kept for
downstream arguments that use the individual conclusions directly.

Source: arXiv:1804.04964, Section 3, proof of Theorem 3, lines 1475--1500. -/
theorem normalSquareVerticalEdge_blockingData
    {κ : RegionInjectivityData (SquareLatticeVertex 7 5)}
    (h : NormalSquareLatticeRectangleInjectivityHypotheses κ)
    (hComplement : κ.IsInjective normalSquareVerticalEdgeComplement) :
    normalSquareVerticalEdge.val.1 ∈ normalSquareVerticalEdgeRed ∧
      normalSquareVerticalEdge.val.2 ∈ normalSquareVerticalEdgeBlue ∧
      κ.IsInjective normalSquareVerticalEdgeRed ∧
      κ.IsInjective normalSquareVerticalEdgeBlue ∧
      κ.IsInjective normalSquareVerticalEdgeComplement ∧
      Disjoint normalSquareVerticalEdgeRed normalSquareVerticalEdgeBlue ∧
      Disjoint normalSquareVerticalEdgeRed normalSquareVerticalEdgeComplement ∧
      Disjoint normalSquareVerticalEdgeBlue normalSquareVerticalEdgeComplement ∧
      normalSquareVerticalEdgeRed ∪ normalSquareVerticalEdgeBlue ∪
          normalSquareVerticalEdgeComplement =
        (Finset.univ : Finset (SquareLatticeVertex 7 5)) := by
  simpa [normalSquareVerticalEdge_blockingDatum, normalSquareVerticalEdgeRed,
    normalSquareVerticalEdgeBlue, normalSquareVerticalEdgeComplement] using
    (normalSquareVerticalEdge_blockingDatum h hComplement).endpoint_injective_disjoint_cover

/-- The normalized vertical edge has red/blue/complement blocking data once the
rotated local $T$-region is injective.

Source: arXiv:1804.04964, Section 3, proof of Theorem 3, lines 1475--1500. -/
theorem normalSquareVerticalEdge_blockingData_of_verticalT
    {κ : RegionInjectivityData (SquareLatticeVertex 7 5)}
    (h : NormalSquareLatticeRectangleInjectivityHypotheses κ)
    (hUnion : RegionInjectivityUnionClosure κ)
    (hT : κ.IsInjective (normalSquareVerticalRegionT (width := 7) (height := 5) 0 0)) :
    normalSquareVerticalEdge.val.1 ∈ normalSquareVerticalEdgeRed ∧
      normalSquareVerticalEdge.val.2 ∈ normalSquareVerticalEdgeBlue ∧
      κ.IsInjective normalSquareVerticalEdgeRed ∧
      κ.IsInjective normalSquareVerticalEdgeBlue ∧
      κ.IsInjective normalSquareVerticalEdgeComplement ∧
      Disjoint normalSquareVerticalEdgeRed normalSquareVerticalEdgeBlue ∧
      Disjoint normalSquareVerticalEdgeRed normalSquareVerticalEdgeComplement ∧
      Disjoint normalSquareVerticalEdgeBlue normalSquareVerticalEdgeComplement ∧
      normalSquareVerticalEdgeRed ∪ normalSquareVerticalEdgeBlue ∪
          normalSquareVerticalEdgeComplement =
        (Finset.univ : Finset (SquareLatticeVertex 7 5)) :=
  normalSquareVerticalEdge_blockingData h (h.verticalComp_injective hUnion hT)

/-- The normalized vertical edge has red/blue/complement blocking data once the
rotated local $T$-region has a rectangular cover.

Source: arXiv:1804.04964, Section 3, proof of Theorem 3, lines 1430--1500. -/
theorem normalSquareVerticalEdge_blockingData_of_verticalTCover
    {κ : RegionInjectivityData (SquareLatticeVertex 7 5)}
    (h : NormalSquareLatticeRectangleInjectivityHypotheses κ)
    (hUnion : RegionInjectivityUnionClosure κ)
    (cover : NormalSquareVerticalRegionTRectangleCover
      (width := 7) (height := 5) 0 0) :
    normalSquareVerticalEdge.val.1 ∈ normalSquareVerticalEdgeRed ∧
      normalSquareVerticalEdge.val.2 ∈ normalSquareVerticalEdgeBlue ∧
      κ.IsInjective normalSquareVerticalEdgeRed ∧
      κ.IsInjective normalSquareVerticalEdgeBlue ∧
      κ.IsInjective normalSquareVerticalEdgeComplement ∧
      Disjoint normalSquareVerticalEdgeRed normalSquareVerticalEdgeBlue ∧
      Disjoint normalSquareVerticalEdgeRed normalSquareVerticalEdgeComplement ∧
      Disjoint normalSquareVerticalEdgeBlue normalSquareVerticalEdgeComplement ∧
      normalSquareVerticalEdgeRed ∪ normalSquareVerticalEdgeBlue ∪
          normalSquareVerticalEdgeComplement =
        (Finset.univ : Finset (SquareLatticeVertex 7 5)) :=
  normalSquareVerticalEdge_blockingData h (h.verticalComp_inj_of_cover hUnion cover)

/-- The normalized vertical edge has red/blue/complement blocking data once
the rotated local $T$-region is injective.

This discharges the complementary-block input of
`normalSquareVerticalEdge_blockingDatum` using the vertical collar identity.

Source: arXiv:1804.04964, Section 3, proof of Theorem 3, lines 1475--1500. -/
def normalSquareVerticalEdge_blockingDatum_of_verticalT
    {κ : RegionInjectivityData (SquareLatticeVertex 7 5)}
    (h : NormalSquareLatticeRectangleInjectivityHypotheses κ)
    (hUnion : RegionInjectivityUnionClosure κ)
    (hT : κ.IsInjective (normalSquareVerticalRegionT (width := 7) (height := 5) 0 0)) :
    NormalEdgeBlockingData κ (squareLatticeGraph 7 5) normalSquareVerticalEdge :=
  normalSquareVerticalEdge_blockingDatum h (h.verticalComp_injective hUnion hT)

/-- The normalized vertical edge has red/blue/complement blocking data once the
rotated local $T$-region has a rectangular cover.

Source: arXiv:1804.04964, Section 3, proof of Theorem 3, lines 1430--1500. -/
def normalSquareVerticalEdge_blockingDatum_of_verticalTCover
    {κ : RegionInjectivityData (SquareLatticeVertex 7 5)}
    (h : NormalSquareLatticeRectangleInjectivityHypotheses κ)
    (hUnion : RegionInjectivityUnionClosure κ)
    (cover : NormalSquareVerticalRegionTRectangleCover
      (width := 7) (height := 5) 0 0) :
    NormalEdgeBlockingData κ (squareLatticeGraph 7 5) normalSquareVerticalEdge :=
  normalSquareVerticalEdge_blockingDatum h (h.verticalComp_inj_of_cover hUnion cover)

/-- The normalized vertical edge supplies the three injective regions used in
the edge-blocked three-site chain.

The complementary-block injectivity remains an explicit input here. The source
comparison and finite-geometry elimination plan are recorded in
`docs/paper-gaps/peps_normal_ft_section3_route.tex`, Section "Remaining
mathematical obligations".

Source: arXiv:1804.04964, Section 3, proof of Theorem 3, lines 1475--1500. -/
theorem normalSquareVerticalEdge_injective_chain
    {κ : RegionInjectivityData (SquareLatticeVertex 7 5)}
    (h : NormalSquareLatticeRectangleInjectivityHypotheses κ)
    (hComplement : κ.IsInjective normalSquareVerticalEdgeComplement) :
    κ.IsInjective normalSquareVerticalEdgeRed ∧
      κ.IsInjective normalSquareVerticalEdgeBlue ∧
      κ.IsInjective normalSquareVerticalEdgeComplement :=
  (normalSquareVerticalEdge_blockingDatum h hComplement).injective_chain

/-- The normalized vertical edge supplies the three injective regions once the
rotated local $T$-region is injective.

Source: arXiv:1804.04964, Section 3, proof of Theorem 3, lines 1475--1500. -/
theorem normalSquareVerticalEdge_injective_chain_of_verticalT
    {κ : RegionInjectivityData (SquareLatticeVertex 7 5)}
    (h : NormalSquareLatticeRectangleInjectivityHypotheses κ)
    (hUnion : RegionInjectivityUnionClosure κ)
    (hT : κ.IsInjective (normalSquareVerticalRegionT (width := 7) (height := 5) 0 0)) :
    κ.IsInjective normalSquareVerticalEdgeRed ∧
      κ.IsInjective normalSquareVerticalEdgeBlue ∧
      κ.IsInjective normalSquareVerticalEdgeComplement :=
  (normalSquareVerticalEdge_blockingDatum_of_verticalT h hUnion hT).injective_chain

/-- The normalized vertical edge supplies the three injective regions once the
rotated local $T$-region has a rectangular cover.

Source: arXiv:1804.04964, Section 3, proof of Theorem 3, lines 1430--1500. -/
theorem normalSquareVerticalEdge_injective_chain_of_verticalTCover
    {κ : RegionInjectivityData (SquareLatticeVertex 7 5)}
    (h : NormalSquareLatticeRectangleInjectivityHypotheses κ)
    (hUnion : RegionInjectivityUnionClosure κ)
    (cover : NormalSquareVerticalRegionTRectangleCover
      (width := 7) (height := 5) 0 0) :
    κ.IsInjective normalSquareVerticalEdgeRed ∧
      κ.IsInjective normalSquareVerticalEdgeBlue ∧
      κ.IsInjective normalSquareVerticalEdgeComplement :=
  (normalSquareVerticalEdge_blockingDatum_of_verticalTCover h hUnion cover).injective_chain

end PEPS
end TNLean
