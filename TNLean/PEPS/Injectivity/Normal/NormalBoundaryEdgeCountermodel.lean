/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Injectivity.Normal.NormalBlocking

/-!
# Rectangular injectivity does not give a blocking around a boundary edge

On the open \(7\times7\) lattice there is a region-injectivity predicate that is closed under
unions and holds for every contiguous \(2\times3\) and \(3\times2\) rectangle, but admits no
red/blue/complement blocking around an edge at the left boundary. The interior tiling argument
therefore does not extend to the boundary of an open lattice without further input at the
boundary. The source has no such edge: Theorem 3 of arXiv:1804.04964 concerns a torus, and
Theorem `normal` assumes the blocking around every edge. See
`docs/paper-gaps/peps_normal_ft_section3_route.tex`, Section "Blocking around an edge".

## References

* [Molnár, Garre-Rubio, Pérez-García, Schuch, Cirac, *Normal projected
  entangled pair states generating the same state*, arXiv:1804.04964,
  Section 3, Theorem 3]
-/

@[expose] public section

open ManyBody (SquareLatticeVertex squareLatticeGraph squareLatticeRightEdge)

namespace TNLean
namespace PEPS

/-- An abstract region-injectivity predicate used to test the left boundary
edge of the open \(7\times7\) rectangle.

A region is declared injective only if containing the left endpoint of the
chosen boundary edge forces it to contain the right endpoint. This predicate
is not asserted to arise from a PEPS tensor. It is a countermodel internal to
the abstract `RegionInjectivityData` interface.

Source comparison: arXiv:1804.04964, Theorem `normal`, lines 1574--1585,
assumes an injective three-part blocking around every edge; it does not derive
that hypothesis from rectangular injectivity on an open rectangle. -/
def leftBoundaryRightEdgeInjectivityCountermodelSeven :
    RegionInjectivityData (SquareLatticeVertex 7 7) where
  IsInjective R :=
    (squareLatticeRightEdge (width := 7) (height := 7) 0 2
      (by decide) (by decide)).val.1 ∈ R →
      (squareLatticeRightEdge (width := 7) (height := 7) 0 2
        (by decide) (by decide)).val.2 ∈ R

/-- The boundary-edge countermodel is closed under unions of injective
regions, as required by the union lemma of the source.

Source comparison: arXiv:1804.04964, Lemma `injective_union`, lines
1322--1404. -/
theorem leftBoundaryRightEdgeInjectivityCountermodelSeven_unionClosure :
    RegionInjectivityUnionClosure leftBoundaryRightEdgeInjectivityCountermodelSeven := by
  constructor
  intro A B hA hB hLeft
  rw [Finset.mem_union] at hLeft ⊢
  exact hLeft.elim (fun h => Or.inl (hA h)) (fun h => Or.inr (hB h))

/-- Every contiguous \(2\times3\) and \(3\times2\) rectangle in the open
\(7\times7\) lattice is injective for the boundary-edge countermodel.

Indeed, any such rectangle containing the left endpoint at horizontal
coordinate zero also contains its right neighbor.

Source comparison: arXiv:1804.04964, Theorem 3, lines 1407--1452. -/
theorem leftBoundaryRightEdgeInjectivityCountermodelSeven_rectangular :
    NormalSquareLatticeRectangleInjectivityHypotheses
      leftBoundaryRightEdgeInjectivityCountermodelSeven := by
  constructor
  all_goals
    intro R hR
    obtain ⟨xStart, yStart, _hx, _hy, rfl⟩ := hR
    intro hLeft
    rw [mem_squareLatticeContiguousRectangle] at hLeft ⊢
    simp only [squareLatticeRightEdge] at hLeft ⊢
    omega

/-- The countermodel admits no red/blue/complement blocking datum at the
chosen left-boundary edge.

The red block contains the left endpoint. Its countermodel injectivity then
places the right endpoint in the red block, contradicting its required
membership in the disjoint blue block.

This is an obstruction only to deriving the open-boundary blocking from the
abstract rectangular-injectivity and union-closure hypotheses. It does not
concern the periodic translationally invariant statement of arXiv:1804.04964,
Theorem 3.

Source comparison: arXiv:1804.04964, Theorem `normal`, lines 1574--1585. -/
theorem not_leftBoundaryRightEdge_blockingData_countermodelSeven :
    ¬ Nonempty
      (NormalEdgeBlockingData leftBoundaryRightEdgeInjectivityCountermodelSeven
        (squareLatticeGraph 7 7)
        (squareLatticeRightEdge (width := 7) (height := 7) 0 2
          (by decide) (by decide))) := by
  rintro ⟨d⟩
  have hRightRed := d.red_injective d.left_mem_red
  exact Finset.disjoint_left.mp d.red_disjoint_blue hRightRed d.right_mem_blue

/-- Rectangular injectivity and union closure alone do not imply an
open-boundary blocking datum in the abstract region-injectivity interface.

The witness is the left-boundary countermodel on the open \(7\times7\)
rectangle. Thus a theorem constructing boundary-near
`NormalEdgeBlockingData` requires additional tensor-level or boundary
injectivity input; it cannot follow from the two abstract hypotheses used by
the interior tiling argument alone.

Source comparison: arXiv:1804.04964, Theorem `normal`, lines 1574--1585,
takes the every-edge injective blocking as a hypothesis. -/
theorem exists_rectangularInjectivity_not_boundaryBlockingData :
    ∃ κ : RegionInjectivityData (SquareLatticeVertex 7 7),
      NormalSquareLatticeRectangleInjectivityHypotheses κ ∧
        RegionInjectivityUnionClosure κ ∧
          ¬ Nonempty
            (NormalEdgeBlockingData κ (squareLatticeGraph 7 7)
              (squareLatticeRightEdge (width := 7) (height := 7) 0 2
                (by decide) (by decide))) :=
  ⟨leftBoundaryRightEdgeInjectivityCountermodelSeven,
    leftBoundaryRightEdgeInjectivityCountermodelSeven_rectangular,
    leftBoundaryRightEdgeInjectivityCountermodelSeven_unionClosure,
    not_leftBoundaryRightEdge_blockingData_countermodelSeven⟩

end PEPS
end TNLean
