/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.PEPS.Graph.Torus.TorusEdgeBlockingRegion
import TNLean.PEPS.Tensor.Torus.TorusTranslationInvariant
import TNLean.PEPS.FundamentalTheorem.Normal.CoarseThreeSite.CoherentFrame

/-!
# The single red-to-blue crossing of the torus edge blocking

The coarse three-site route discharges the per-edge gauge from the single-crossing hypothesis
`∀ g, IsCrossingEdge A red blue g ↔ g = e`.  This file proves that hypothesis for the horizontal
and vertical edge blockings of `TNLean/PEPS/Graph/Torus/TorusEdgeBlockingRegion.lean`, where the red
and blue blocks meet only along the distinguished edge.

The discrete-torus subtlety over the open lattice is the cyclic adjacency: a horizontal step
`v.1 + 1 = w.1` is read in `ZMod width`.  Inside the bounding window of the blocking a cyclic step
either adds without wrapping (`val_add_of_lt`), where the open-lattice crossing argument carries
over, or wraps to the zero coordinate; a wrapped step cannot cross between the red and blue
blocks, because the zero column (row) lies strictly left of (below) both blocks whenever the
window starts at coordinate one or later.  The blocking may therefore touch the seam on the far
side (`xStart + 5 = width`, `yStart + 5 = height`), as it does at the anchor used for the
source's sizes `n, m ≥ 7`.

## References

* [Molnár, Garre-Rubio, Pérez-García, Schuch, Cirac, *Normal projected entangled pair states
  generating the same state*, arXiv:1804.04964, Section 3, proof of Theorem 3, lines 1449--1500 of
  `Papers/1804.04964/paper_normal.tex`](https://arxiv.org/abs/1804.04964)
-/

open ManyBody (Edge)

namespace TNLean
namespace PEPS

variable {width height : ℕ} [NeZero width] [NeZero height]
  [Fact (1 < width)] [Fact (1 < height)] {d : ℕ}

/-! ### Coordinate values of a cyclic step inside the no-wraparound window -/

omit [NeZero width] [NeZero height] [Fact (1 < height)] in
/-- A horizontal cyclic step `v.1 + 1 = w.1` reads as an ordinary coordinate step when the source
value plus one stays below the width. -/
theorem torus_horizontal_step_val {v w : TorusVertex width height} (h : v.1 + 1 = w.1)
    (hlt : v.1.val + 1 < width) :
    w.1.val = v.1.val + 1 := by
  rw [← h, ZMod.val_add_of_lt (by rw [ZMod.val_one]; omega), ZMod.val_one]

omit [NeZero height] [Fact (1 < height)] in
/-- A horizontal cyclic step `v.1 + 1 = w.1` wraps to the zero column when the source value is
the last column. -/
theorem torus_horizontal_step_val_wrap {v w : TorusVertex width height} (h : v.1 + 1 = w.1)
    (heq : v.1.val + 1 = width) :
    w.1.val = 0 := by
  rw [← h, ZMod.val_add, ZMod.val_one, heq, Nat.mod_self]

omit [NeZero width] [NeZero height] [Fact (1 < width)] in
/-- A vertical cyclic step `v.2 + 1 = w.2` reads as an ordinary coordinate step when the source
value plus one stays below the height. -/
theorem torus_vertical_step_val {v w : TorusVertex width height} (h : v.2 + 1 = w.2)
    (hlt : v.2.val + 1 < height) :
    w.2.val = v.2.val + 1 := by
  rw [← h, ZMod.val_add_of_lt (by rw [ZMod.val_one]; omega), ZMod.val_one]

omit [NeZero width] [Fact (1 < width)] in
/-- A vertical cyclic step `v.2 + 1 = w.2` wraps to the zero row when the source value is the
last row. -/
theorem torus_vertical_step_val_wrap {v w : TorusVertex width height} (h : v.2 + 1 = w.2)
    (heq : v.2.val + 1 = height) :
    w.2.val = 0 := by
  rw [← h, ZMod.val_add, ZMod.val_one, heq, Nat.mod_self]

omit [NeZero width] [NeZero height] [Fact (1 < width)] [Fact (1 < height)] in
/-- The horizontal coordinate value is preserved by a vertical cyclic step. -/
theorem torus_eq_fst_val {v w : TorusVertex width height} (h : v.1 = w.1) :
    v.1.val = w.1.val := by rw [h]

omit [NeZero width] [NeZero height] [Fact (1 < width)] [Fact (1 < height)] in
/-- The vertical coordinate value is preserved by a horizontal cyclic step. -/
theorem torus_eq_snd_val {v w : TorusVertex width height} (h : v.2 = w.2) :
    v.2.val = w.2.val := by rw [h]

/-! ### Coordinate values of a torus edge

The two facts every crossing argument below starts from: the ordered-endpoint
convention in coordinate-value form, and the case list of a cyclic step. -/

/-- The ordered endpoints of a torus edge in coordinate-value form: the first endpoint has the
smaller horizontal coordinate, or the two horizontal coordinates agree and the first endpoint has
the smaller vertical coordinate. -/
theorem torusEdge_val_lt (g : Edge (torusGraph width height)) :
    g.val.1.1.val < g.val.2.1.val ∨
      (g.val.1.1.val = g.val.2.1.val ∧ g.val.1.2.val < g.val.2.2.val) := by
  have hlex : (g.val.1 : TorusVertex width height) < g.val.2 := g.property.1
  change toLex (g.val.1.1.val, g.val.1.2.val) < toLex (g.val.2.1.val, g.val.2.2.val) at hlex
  rw [Prod.Lex.toLex_lt_toLex] at hlex
  exact hlex

/-- **The coordinate values of the two endpoints of a torus edge.**

A torus edge is a horizontal or a vertical cyclic step, so its four endpoint coordinate values
satisfy one of eight arithmetic alternatives: the two endpoints share a row and their columns
differ by one in either orientation, or one of the two wraps the seam, that is steps from the last
column to the zero column; and the transposed statement for a vertical step.  This is the
disjunctive assembly of the single-step lemmas above over the adjacency of the torus graph, and it
is the only form of the adjacency the crossing arguments below use: each of them pins the four
coordinate values by discharging the alternatives against the coordinate ranges of the two blocks.

Source: arXiv:1804.04964, Section 3, proof of Theorem 3, lines 1475--1500 of
`Papers/1804.04964/paper_normal.tex`. -/
theorem torusEdge_val_cases (g : Edge (torusGraph width height)) :
    (g.val.1.2.val = g.val.2.2.val ∧
        (g.val.2.1.val = g.val.1.1.val + 1 ∨ (g.val.1.1.val + 1 = width ∧ g.val.2.1.val = 0) ∨
          g.val.1.1.val = g.val.2.1.val + 1 ∨ (g.val.2.1.val + 1 = width ∧ g.val.1.1.val = 0))) ∨
      (g.val.1.1.val = g.val.2.1.val ∧
        (g.val.2.2.val = g.val.1.2.val + 1 ∨ (g.val.1.2.val + 1 = height ∧ g.val.2.2.val = 0) ∨
          g.val.1.2.val = g.val.2.2.val + 1 ∨ (g.val.2.2.val + 1 = height ∧ g.val.1.2.val = 0))) :=
            by
  have hadj := g.property.2
  rw [torusGraph_adj, torusHorizontalNeighbor, torusVerticalNeighbor] at hadj
  rcases hadj with ⟨hrow, hstep | hstep⟩ | ⟨hcol, hstep | hstep⟩
  · refine Or.inl ⟨torus_eq_snd_val hrow, ?_⟩
    by_cases hnowrap : g.val.1.1.val + 1 < width
    · exact Or.inl (torus_horizontal_step_val hstep hnowrap)
    · have hwrap : g.val.1.1.val + 1 = width := by have := ZMod.val_lt g.val.1.1; omega
      exact Or.inr (Or.inl ⟨hwrap, torus_horizontal_step_val_wrap hstep hwrap⟩)
  · refine Or.inl ⟨torus_eq_snd_val hrow, ?_⟩
    by_cases hnowrap : g.val.2.1.val + 1 < width
    · exact Or.inr (Or.inr (Or.inl (torus_horizontal_step_val hstep hnowrap)))
    · have hwrap : g.val.2.1.val + 1 = width := by have := ZMod.val_lt g.val.2.1; omega
      exact Or.inr (Or.inr (Or.inr ⟨hwrap, torus_horizontal_step_val_wrap hstep hwrap⟩))
  · refine Or.inr ⟨torus_eq_fst_val hcol, ?_⟩
    by_cases hnowrap : g.val.1.2.val + 1 < height
    · exact Or.inl (torus_vertical_step_val hstep hnowrap)
    · have hwrap : g.val.1.2.val + 1 = height := by have := ZMod.val_lt g.val.1.2; omega
      exact Or.inr (Or.inl ⟨hwrap, torus_vertical_step_val_wrap hstep hwrap⟩)
  · refine Or.inr ⟨torus_eq_fst_val hcol, ?_⟩
    by_cases hnowrap : g.val.2.2.val + 1 < height
    · exact Or.inr (Or.inr (Or.inl (torus_vertical_step_val hstep hnowrap)))
    · have hwrap : g.val.2.2.val + 1 = height := by have := ZMod.val_lt g.val.2.2; omega
      exact Or.inr (Or.inr (Or.inr ⟨hwrap, torus_vertical_step_val_wrap hstep hwrap⟩))

/-! ### The red-to-blue membership split

Every crossing argument below closes the same way: the two boundary-membership
hypotheses of the edge each say that one endpoint lies in the block and the other does
not, and all four resulting assignments of the endpoints to the two blocks are decided by
the coordinate ranges of the blocks. -/

/-- Split the two boundary-membership hypotheses of a crossing edge into the four
assignments of its endpoints to the red and the blue block, turn the two non-membership
hypotheses into coordinate implications, and close every branch by linear arithmetic over
the coordinate values.  The form `crossing_blocks hRed hBlue ⊢` also normalizes the goal,
for a goal that is itself a conjunction of coordinate bounds. -/
syntax "crossing_blocks " ident ident (" ⊢")? : tactic

macro_rules
  | `(tactic| crossing_blocks $hR:ident $hB:ident) =>
    `(tactic|
      (rcases $hR:ident with ⟨hr, hrn⟩ | ⟨hrn, hr⟩ <;>
        rcases $hB:ident with ⟨hb, hbn⟩ | ⟨hbn, hb⟩ <;>
        (simp only [not_and, not_lt] at hrn hbn; omega)))
  | `(tactic| crossing_blocks $hR:ident $hB:ident ⊢) =>
    `(tactic|
      (rcases $hR:ident with ⟨hr, hrn⟩ | ⟨hrn, hr⟩ <;>
        rcases $hB:ident with ⟨hb, hbn⟩ | ⟨hbn, hb⟩ <;>
        (simp only [not_and, not_lt] at hrn hbn ⊢; omega)))

/-! ### The reference horizontal and vertical edges -/

/-- The distinguished horizontal edge of the blocking at offset `(xStart, yStart)`: the edge from
`(xStart + 1, yStart + 2)` to `(xStart + 2, yStart + 2)`.  This is the only red-to-blue crossing. -/
def torusHorizontalReferenceEdge (xStart yStart : ℕ) : Edge (torusGraph width height) :=
  torusRightEdge ((xStart + 1 : ℕ), (yStart + 2 : ℕ))

/-- The distinguished vertical edge of the blocking at offset `(xStart, yStart)`: the edge from
`(xStart + 2, yStart + 1)` to `(xStart + 2, yStart + 2)`.  This is the only red-to-blue crossing. -/
def torusVerticalReferenceEdge (xStart yStart : ℕ) : Edge (torusGraph width height) :=
  torusUpEdge ((xStart + 2 : ℕ), (yStart + 1 : ℕ))

/-- Ordered endpoints of a torus right edge that avoids wraparound: the first endpoint is the lower
horizontal coordinate. -/
theorem torusRightEdge_endpoints_of_lt {p : TorusVertex width height}
    (hlt : p.1.val + 1 < width) :
    (torusRightEdge p).val.1 = p ∧ (torusRightEdge p).val.2 = (p.1 + 1, p.2) := by
  have hadj : (torusGraph width height).Adj p (p.1 + 1, p.2) := torusGraph_adj_right p.1 p.2
  have hcmp : p < ((p.1 + 1, p.2) : TorusVertex width height) := by
    change toLex (p.1.val, p.2.val) < toLex ((p.1 + 1).val, p.2.val)
    rw [Prod.Lex.toLex_lt_toLex]
    exact Or.inl (by rw [ZMod.val_add_of_lt (by rw [ZMod.val_one]; omega), ZMod.val_one]; omega)
  rw [torusRightEdge, ManyBody.Edge.ofAdj_of_lt hadj hcmp]
  exact ⟨rfl, rfl⟩

/-- Ordered endpoints of a torus up edge that avoids wraparound: the first endpoint is the lower
vertical coordinate. -/
theorem torusUpEdge_endpoints_of_lt {p : TorusVertex width height}
    (hlt : p.2.val + 1 < height) :
    (torusUpEdge p).val.1 = p ∧ (torusUpEdge p).val.2 = (p.1, p.2 + 1) := by
  have hadj : (torusGraph width height).Adj p (p.1, p.2 + 1) := torusGraph_adj_up p.1 p.2
  have hcmp : p < ((p.1, p.2 + 1) : TorusVertex width height) := by
    change toLex (p.1.val, p.2.val) < toLex (p.1.val, (p.2 + 1).val)
    rw [Prod.Lex.toLex_lt_toLex]
    exact Or.inr ⟨rfl, by
      rw [ZMod.val_add_of_lt (by rw [ZMod.val_one]; omega), ZMod.val_one]
      omega⟩
  rw [torusUpEdge, ManyBody.Edge.ofAdj_of_lt hadj hcmp]
  exact ⟨rfl, rfl⟩

omit [Fact (1 < width)] [Fact (1 < height)] in
/-- Two torus vertices with equal coordinate values are equal. -/
theorem torusVertex_eq_of_val_eq {v w : TorusVertex width height}
    (h1 : v.1.val = w.1.val) (h2 : v.2.val = w.2.val) : v = w :=
  Prod.ext (ZMod.val_injective width h1) (ZMod.val_injective height h2)

/-- The four endpoint coordinate values of the distinguished horizontal edge, when the offset
avoids wraparound. -/
theorem horizontalReferenceEdge_val {xStart yStart : ℕ}
    (hxw : xStart + 2 < width) (hyh : yStart + 2 < height) :
    (torusHorizontalReferenceEdge (width := width) (height := height) xStart yStart).val.1.1.val =
        xStart + 1 ∧
      (torusHorizontalReferenceEdge (width := width) (height := height) xStart yStart).val.1.2.val =
        yStart + 2 ∧
      (torusHorizontalReferenceEdge (width := width) (height := height) xStart yStart).val.2.1.val =
        xStart + 2 ∧
      (torusHorizontalReferenceEdge (width := width) (height := height)
        xStart yStart).val.2.2.val = yStart + 2 := by
  have href := torusRightEdge_endpoints_of_lt (p := ((xStart + 1 : ℕ), (yStart + 2 : ℕ)))
    (width := width) (height := height) (by rw [ZMod.val_cast_of_lt (by omega)]; omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [torusHorizontalReferenceEdge, href.1]; exact ZMod.val_cast_of_lt (by omega)
  · rw [torusHorizontalReferenceEdge, href.1]; exact ZMod.val_cast_of_lt (by omega)
  · rw [torusHorizontalReferenceEdge, href.2]
    change ((xStart + 1 : ℕ) + 1 : ZMod width).val = xStart + 2
    rw [show ((xStart + 1 : ℕ) + 1 : ZMod width) = ((xStart + 2 : ℕ) : ZMod width) from by
      push_cast; ring]
    exact ZMod.val_cast_of_lt (by omega)
  · rw [torusHorizontalReferenceEdge, href.2]; exact ZMod.val_cast_of_lt (by omega)

/-! ### The single red-to-blue crossing of the horizontal edge blocking -/

/-- **The red-to-blue crossings of the horizontal torus edge blocking are the single distinguished
edge.**

The red block (the removed vertical edge block) and the blue block (the removed horizontal edge
block) meet only along the distinguished horizontal edge.  Hence an edge crosses between them iff it
is that edge.  The bounding window may touch the seam on the right and top (`xStart + 5 = width`,
`yStart + 5 = height`): a horizontal step wrapping the seam lands in the zero column, which lies
strictly left of both blocks since `1 ≤ xStart`, so a wrapped step never crosses.

Source: arXiv:1804.04964, Section 3, proof of Theorem 3, lines 1449--1500 of
`Papers/1804.04964/paper_normal.tex`. -/
theorem isCrossingEdge_torusHorizontalEdge
    (A : Tensor (torusGraph width height) d) {xStart yStart : ℕ}
    (hx0 : 1 ≤ xStart) (hxw : xStart + 5 ≤ width) (hyh : yStart + 5 ≤ height)
    (g : Edge (torusGraph width height)) :
    IsCrossingEdge (G := torusGraph width height) A
        (torusHorizontalEdgeRed xStart yStart) (torusHorizontalEdgeBlue xStart yStart) g ↔
      g = torusHorizontalReferenceEdge xStart yStart := by
  constructor
  · rintro ⟨hRed, hBlue⟩
    -- Both endpoints lie in the window: one in red, one in blue.
    simp only [ManyBody.IsRegionBoundaryEdge, mem_torusHorizontalEdgeRed,
      mem_torusHorizontalEdgeBlue]
      at hRed hBlue
    -- Both endpoints lie in the bounding window of the hole, so their coordinate values are
    -- below `xStart + 5 ≤ width` and `yStart + 5 ≤ height`.
    have hwin : g.val.1.1.val < xStart + 5 ∧ g.val.2.1.val < xStart + 5 ∧
        g.val.1.2.val < yStart + 5 ∧ g.val.2.2.val < yStart + 5 := by
      crossing_blocks hRed hBlue ⊢
    obtain ⟨hw1, hw2, hw3, hw4⟩ := hwin
    -- The ordered-endpoint convention `g.1.1 < g.1.2` in coordinate-value form.
    have hlt := torusEdge_val_lt g
    -- Pin the four coordinate values of `g` to the distinguished edge's coordinates.  A
    -- horizontal step wrapping the seam lands in the zero column, left of both blocks.
    have hcoord : g.val.1.1.val = xStart + 1 ∧ g.val.1.2.val = yStart + 2 ∧
        g.val.2.1.val = xStart + 2 ∧ g.val.2.2.val = yStart + 2 := by
      rcases torusEdge_val_cases g with ⟨hpar, hstep⟩ | ⟨hpar, hstep⟩ <;>
        crossing_blocks hRed hBlue
    obtain ⟨hc1, hc2, hc3, hc4⟩ := hcoord
    -- The reference edge's endpoint coordinate values.
    obtain ⟨hr11, hr12, hr21, hr22⟩ := horizontalReferenceEdge_val
      (width := width) (height := height) (xStart := xStart) (yStart := yStart)
      (by omega) (by omega)
    apply Subtype.ext
    refine Prod.ext (torusVertex_eq_of_val_eq ?_ ?_) (torusVertex_eq_of_val_eq ?_ ?_)
    · rw [hc1, hr11]
    · rw [hc2, hr12]
    · rw [hc3, hr21]
    · rw [hc4, hr22]
  · rintro rfl
    obtain ⟨hr11, hr12, hr21, hr22⟩ := horizontalReferenceEdge_val
      (width := width) (height := height) (xStart := xStart) (yStart := yStart)
      (by omega) (by omega)
    refine ⟨Or.inl ⟨?_, ?_⟩, Or.inr ⟨?_, ?_⟩⟩
    · rw [mem_torusHorizontalEdgeRed]; omega
    · rw [mem_torusHorizontalEdgeRed]; omega
    · rw [mem_torusHorizontalEdgeBlue]; omega
    · rw [mem_torusHorizontalEdgeBlue]; omega

/-- The four endpoint coordinate values of the distinguished vertical edge, when the offset avoids
wraparound. -/
theorem verticalReferenceEdge_val {xStart yStart : ℕ}
    (hxw : xStart + 2 < width) (hyh : yStart + 2 < height) :
    (torusVerticalReferenceEdge (width := width) (height := height) xStart yStart).val.1.1.val =
        xStart + 2 ∧
      (torusVerticalReferenceEdge (width := width) (height := height) xStart yStart).val.1.2.val =
        yStart + 1 ∧
      (torusVerticalReferenceEdge (width := width) (height := height) xStart yStart).val.2.1.val =
        xStart + 2 ∧
      (torusVerticalReferenceEdge (width := width) (height := height)
        xStart yStart).val.2.2.val = yStart + 2 := by
  have href := torusUpEdge_endpoints_of_lt (p := ((xStart + 2 : ℕ), (yStart + 1 : ℕ)))
    (width := width) (height := height) (by rw [ZMod.val_cast_of_lt (by omega)]; omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [torusVerticalReferenceEdge, href.1]; exact ZMod.val_cast_of_lt (by omega)
  · rw [torusVerticalReferenceEdge, href.1]; exact ZMod.val_cast_of_lt (by omega)
  · rw [torusVerticalReferenceEdge, href.2]; exact ZMod.val_cast_of_lt (by omega)
  · rw [torusVerticalReferenceEdge, href.2]
    change ((yStart + 1 : ℕ) + 1 : ZMod height).val = yStart + 2
    rw [show ((yStart + 1 : ℕ) + 1 : ZMod height) = ((yStart + 2 : ℕ) : ZMod height) from by
      push_cast; ring]
    exact ZMod.val_cast_of_lt (by omega)

/-! ### The single red-to-blue crossing of the vertical edge blocking -/

/-- **The red-to-blue crossings of the vertical torus edge blocking are the single distinguished
edge.**

The rotated counterpart of `isCrossingEdge_torusHorizontalEdge`: the red block (the removed
horizontal edge block) and the blue block (the removed vertical edge block) meet only along the
distinguished vertical edge.  The bounding window may touch the seam on the right and top: a
vertical step wrapping the seam lands in the zero row, which lies strictly below both blocks
since `1 ≤ yStart`, so a wrapped step never crosses.

Source: arXiv:1804.04964, Section 3, proof of Theorem 3, lines 1449--1500 of
`Papers/1804.04964/paper_normal.tex`. -/
theorem isCrossingEdge_torusVerticalEdge
    (A : Tensor (torusGraph width height) d) {xStart yStart : ℕ}
    (hy0 : 1 ≤ yStart) (hxw : xStart + 5 ≤ width) (hyh : yStart + 5 ≤ height)
    (g : Edge (torusGraph width height)) :
    IsCrossingEdge (G := torusGraph width height) A
        (torusVerticalEdgeRed xStart yStart) (torusVerticalEdgeBlue xStart yStart) g ↔
      g = torusVerticalReferenceEdge xStart yStart := by
  constructor
  · rintro ⟨hRed, hBlue⟩
    simp only [ManyBody.IsRegionBoundaryEdge, mem_torusVerticalEdgeRed, mem_torusVerticalEdgeBlue]
      at hRed hBlue
    have hwin : g.val.1.1.val < xStart + 5 ∧ g.val.2.1.val < xStart + 5 ∧
        g.val.1.2.val < yStart + 5 ∧ g.val.2.2.val < yStart + 5 := by
      crossing_blocks hRed hBlue ⊢
    obtain ⟨hw1, hw2, hw3, hw4⟩ := hwin
    have hlt := torusEdge_val_lt g
    have hcoord : g.val.1.1.val = xStart + 2 ∧ g.val.1.2.val = yStart + 1 ∧
        g.val.2.1.val = xStart + 2 ∧ g.val.2.2.val = yStart + 2 := by
      rcases torusEdge_val_cases g with ⟨hpar, hstep⟩ | ⟨hpar, hstep⟩ <;>
        crossing_blocks hRed hBlue
    obtain ⟨hc1, hc2, hc3, hc4⟩ := hcoord
    obtain ⟨hr11, hr12, hr21, hr22⟩ := verticalReferenceEdge_val
      (width := width) (height := height) (xStart := xStart) (yStart := yStart)
      (by omega) (by omega)
    apply Subtype.ext
    refine Prod.ext (torusVertex_eq_of_val_eq ?_ ?_) (torusVertex_eq_of_val_eq ?_ ?_)
    · rw [hc1, hr11]
    · rw [hc2, hr12]
    · rw [hc3, hr21]
    · rw [hc4, hr22]
  · rintro rfl
    obtain ⟨hr11, hr12, hr21, hr22⟩ := verticalReferenceEdge_val
      (width := width) (height := height) (xStart := xStart) (yStart := yStart)
      (by omega) (by omega)
    refine ⟨Or.inl ⟨?_, ?_⟩, Or.inr ⟨?_, ?_⟩⟩
    · rw [mem_torusVerticalEdgeRed]; omega
    · rw [mem_torusVerticalEdgeRed]; omega
    · rw [mem_torusVerticalEdgeBlue]; omega
    · rw [mem_torusVerticalEdgeBlue]; omega

end PEPS
end TNLean
