/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.FundamentalTheorem.Normal.CoarseThreeSite.CoherentFrame
public import TNLean.PEPS.Graph.Torus.TorusEdgeCoordinates
public import TNLean.PEPS.Graph.Torus.TorusRectangleRegion

/-!
# One-orientation window injectivity and the staircase end pair on the torus

The two-dimensional strengthening of the normal PEPS Fundamental Theorem
(arXiv:1804.04964, the corollary at lines 2297--2318 of
`Papers/1804.04964/paper_normal.tex`) assumes injectivity of a single rectangle
shape: every contiguous `L × K` region of the torus, one orientation only, with
the sizes `n ≥ 2L + 1` and `m ≥ 2K + 1`.  This file treats the staircase end pair
of the overlapping-window chain around a horizontal edge: two diagonally offset
`L × K` windows whose only joining lattice edge is the distinguished edge itself
(`isCrossingEdge_horizontalStaircase`).

The single-crossing geometry of the end pair is the reason the bond operator
extracted by the window chain lives on one edge.

## References

* [Molnár, Garre-Rubio, Pérez-García, Schuch, Cirac, *Normal projected
  entangled pair states generating the same state*, arXiv:1804.04964, the
  corollary and proof sketch at lines 2296--2445 of
  `Papers/1804.04964/paper_normal.tex`](https://arxiv.org/abs/1804.04964)
-/

@[expose] public section

open ManyBody (Edge)

namespace TNLean
namespace PEPS

variable {width height : ℕ} [NeZero width] [NeZero height]

/-! ### The staircase end pair around a horizontal edge

The overlapping-window chain around a horizontal edge ends on two diagonally
offset `L × K` windows: the left window `[a, a + L) × [b, b + K)`, containing
the left endpoint of the edge at its top-right corner, and the right window
`[a + L, a + 2L) × [b + K - 1, b + 2K - 1)`, containing the right endpoint at
its bottom-left corner.  Their column ranges are disjoint and their row ranges
meet exactly in the row `b + K - 1`, so the only lattice edge joining them is
the distinguished edge. -/

variable [Fact (1 < width)] [Fact (1 < height)]

/-- The four endpoint coordinate values of the distinguished edge of the
horizontal staircase pair: the right edge at `(a + L - 1, b + K - 1)`, when
the coordinates avoid wraparound. -/
theorem horizontalStaircaseEdge_val {L K a b : ℕ} (hL : 0 < L)
    (hxw : a + L < width) (hyh : b + K - 1 < height) :
    (torusRightEdge (((a + L - 1 : ℕ) : ZMod width), ((b + K - 1 : ℕ) : ZMod height)) :
        Edge (torusGraph width height)).val.1.1.val = a + L - 1 ∧
      (torusRightEdge (((a + L - 1 : ℕ) : ZMod width),
        ((b + K - 1 : ℕ) : ZMod height)) :
          Edge (torusGraph width height)).val.1.2.val = b + K - 1 ∧
      (torusRightEdge (((a + L - 1 : ℕ) : ZMod width),
        ((b + K - 1 : ℕ) : ZMod height)) :
          Edge (torusGraph width height)).val.2.1.val = a + L ∧
      (torusRightEdge (((a + L - 1 : ℕ) : ZMod width),
        ((b + K - 1 : ℕ) : ZMod height)) :
          Edge (torusGraph width height)).val.2.2.val = b + K - 1 := by
  have href := torusRightEdge_endpoints_of_lt
    (p := (((a + L - 1 : ℕ) : ZMod width), ((b + K - 1 : ℕ) : ZMod height)))
    (width := width) (height := height)
    (by rw [ZMod.val_cast_of_lt (by omega)]; omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [href.1]; exact ZMod.val_cast_of_lt (by omega)
  · rw [href.1]; exact ZMod.val_cast_of_lt (by omega)
  · rw [href.2]
    change (((a + L - 1 : ℕ) : ZMod width) + 1).val = a + L
    rw [show ((a + L - 1 : ℕ) : ZMod width) + 1 = ((a + L : ℕ) : ZMod width) from by
      rw [← Nat.cast_add_one]; congr 1; omega]
    exact ZMod.val_cast_of_lt (by omega)
  · rw [href.2]; exact ZMod.val_cast_of_lt (by omega)

/-- **The single crossing of the horizontal staircase pair.**

The two diagonally offset `L × K` windows around a horizontal edge --- the left
window `[a, a + L) × [b, b + K)` and the right window
`[a + L, a + 2L) × [b + K - 1, b + 2K - 1)` --- are joined by exactly one
lattice edge, the right edge at `(a + L - 1, b + K - 1)`: a horizontal step
between them forces the columns `a + L - 1`, `a + L` and the single common row
`b + K - 1`, a vertical step is impossible since the column ranges are
disjoint, and a step wrapping the seam lands in the zero column, left of both
windows since `1 ≤ a`.  This single-crossing geometry is what makes the bond
operator extracted by the overlapping-window chain live on the one
distinguished edge.

Source: arXiv:1804.04964, proof sketch at lines 2320--2445 of
`Papers/1804.04964/paper_normal.tex` (the comparison of the first and the last
window); scoped in `docs/paper-gaps/peps_normal_ft_2d_overlap.tex`. -/
theorem isCrossingEdge_horizontalStaircase {d : ℕ}
    (A : Tensor (torusGraph width height) d) {L K a b : ℕ}
    (hL : 0 < L) (hK : 0 < K) (ha0 : 1 ≤ a)
    (haw : a + 2 * L ≤ width) (hbh : b + 2 * K - 1 ≤ height)
    (g : Edge (torusGraph width height)) :
    IsCrossingEdge (G := torusGraph width height) A
        (torusContiguousRectangle a b L K)
        (torusContiguousRectangle (a + L) (b + K - 1) L K) g ↔
      g = torusRightEdge (((a + L - 1 : ℕ) : ZMod width),
        ((b + K - 1 : ℕ) : ZMod height)) := by
  constructor
  · rintro ⟨hRed, hBlue⟩
    simp only [ManyBody.IsRegionBoundaryEdge, mem_torusContiguousRectangle] at hRed hBlue
    -- The ordered-endpoint convention `g.1.1 < g.1.2` in coordinate-value form.
    have hlt := torusEdge_val_lt g
    -- Pin the four coordinate values of `g` to the distinguished edge's coordinates.
    have hcoord : g.val.1.1.val = a + L - 1 ∧ g.val.1.2.val = b + K - 1 ∧
        g.val.2.1.val = a + L ∧ g.val.2.2.val = b + K - 1 := by
      rcases torusEdge_val_cases g with ⟨hpar, hstep⟩ | ⟨hpar, hstep⟩ <;>
        rcases hRed with ⟨hr, hrn⟩ | ⟨hrn, hr⟩ <;>
        rcases hBlue with ⟨hb, hbn⟩ | ⟨hbn, hb⟩ <;>
        (simp only [not_and, not_lt] at hrn hbn; omega)
    obtain ⟨hc1, hc2, hc3, hc4⟩ := hcoord
    obtain ⟨hr11, hr12, hr21, hr22⟩ := horizontalStaircaseEdge_val
      (width := width) (height := height) (L := L) (K := K) (a := a) (b := b)
      hL (by omega) (by omega)
    apply Subtype.ext
    refine Prod.ext (torusVertex_eq_of_val_eq ?_ ?_) (torusVertex_eq_of_val_eq ?_ ?_)
    · rw [hc1, hr11]
    · rw [hc2, hr12]
    · rw [hc3, hr21]
    · rw [hc4, hr22]
  · rintro rfl
    obtain ⟨hr11, hr12, hr21, hr22⟩ := horizontalStaircaseEdge_val
      (width := width) (height := height) (L := L) (K := K) (a := a) (b := b)
      hL (by omega) (by omega)
    refine ⟨Or.inl ⟨?_, ?_⟩, Or.inr ⟨?_, ?_⟩⟩
    · rw [mem_torusContiguousRectangle]; omega
    · rw [mem_torusContiguousRectangle]; omega
    · rw [mem_torusContiguousRectangle]; omega
    · rw [mem_torusContiguousRectangle]; omega

end PEPS
end TNLean
