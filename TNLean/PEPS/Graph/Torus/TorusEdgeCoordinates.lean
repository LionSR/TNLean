/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Graph.Torus.TorusLatticeGraph
public import Mathlib.Data.ZMod.Basic
import QICLean.Algebra.Combinatorics.ZModIntCast

/-!
# Coordinate values of the endpoints of a torus edge

A horizontal edge of the discrete torus is a cyclic step `v.1 + 1 = w.1` in `ZMod width`. Its
coordinate values either increase by one, or the step wraps from the last column to the zero
column; likewise for a vertical edge. This file reads both endpoints of a torus edge in coordinate
values (`torusEdge_val_lt`, `torusEdge_val_cases`) and gives the ordered endpoints of a right edge
and of an up edge that do not wrap, and the criterion for the storage order of either.

## References

* [Molnár, Garre-Rubio, Pérez-García, Schuch, Cirac, *Normal projected entangled pair states
  generating the same state*, arXiv:1804.04964, Section 4, proof of Theorem 3, lines 1449--1500 of
  `Papers/1804.04964/paper_normal.tex`](https://arxiv.org/abs/1804.04964)
-/

@[expose] public section

open ManyBody (Edge)

namespace TNLean
namespace PEPS

variable {width height : ℕ} [NeZero width] [NeZero height]
  [Fact (1 < width)] [Fact (1 < height)]

/-! ### Coordinate values of a cyclic step -/

omit [NeZero width] [NeZero height] [Fact (1 < height)] in
/-- A horizontal cyclic step `v.1 + 1 = w.1` reads as an ordinary coordinate step when the source
value plus one stays below the width. -/
private theorem torus_horizontal_step_val {v w : TorusVertex width height} (h : v.1 + 1 = w.1)
    (hlt : v.1.val + 1 < width) :
    w.1.val = v.1.val + 1 := by
  rw [← h, ZMod.val_add_of_lt (by rw [ZMod.val_one]; omega), ZMod.val_one]

omit [NeZero height] [Fact (1 < height)] in
/-- A horizontal cyclic step `v.1 + 1 = w.1` wraps to the zero column when the source value is
the last column. -/
private theorem torus_horizontal_step_val_wrap {v w : TorusVertex width height} (h : v.1 + 1 = w.1)
    (heq : v.1.val + 1 = width) :
    w.1.val = 0 := by
  rw [← h, ZMod.val_add, ZMod.val_one, heq, Nat.mod_self]

omit [NeZero width] [NeZero height] [Fact (1 < width)] in
/-- A vertical cyclic step `v.2 + 1 = w.2` reads as an ordinary coordinate step when the source
value plus one stays below the height. -/
private theorem torus_vertical_step_val {v w : TorusVertex width height} (h : v.2 + 1 = w.2)
    (hlt : v.2.val + 1 < height) :
    w.2.val = v.2.val + 1 := by
  rw [← h, ZMod.val_add_of_lt (by rw [ZMod.val_one]; omega), ZMod.val_one]

omit [NeZero width] [Fact (1 < width)] in
/-- A vertical cyclic step `v.2 + 1 = w.2` wraps to the zero row when the source value is the
last row. -/
private theorem torus_vertical_step_val_wrap {v w : TorusVertex width height} (h : v.2 + 1 = w.2)
    (heq : v.2.val + 1 = height) :
    w.2.val = 0 := by
  rw [← h, ZMod.val_add, ZMod.val_one, heq, Nat.mod_self]

omit [NeZero width] [NeZero height] [Fact (1 < width)] [Fact (1 < height)] in
/-- The horizontal coordinate value is preserved by a vertical cyclic step. -/
private theorem torus_eq_fst_val {v w : TorusVertex width height} (h : v.1 = w.1) :
    v.1.val = w.1.val := by rw [h]

omit [NeZero width] [NeZero height] [Fact (1 < width)] [Fact (1 < height)] in
/-- The vertical coordinate value is preserved by a horizontal cyclic step. -/
private theorem torus_eq_snd_val {v w : TorusVertex width height} (h : v.2 = w.2) :
    v.2.val = w.2.val := by rw [h]

/-! ### Coordinate values of a torus edge -/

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
column to the zero column; and the transposed statement for a vertical step.

Source: arXiv:1804.04964, Section 4, proof of Theorem 3, lines 1475--1500 of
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

/-! ### Ordered endpoints of right and up edges -/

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

/-! ### The storage order of right and up edges

An edge is stored with its smaller endpoint first. A right (up) edge is therefore stored in the
natural cyclic order, second endpoint the cyclic successor of the first, unless it wraps the torus
seam, where its endpoints are swapped. -/

/-- At a right edge, the stored first endpoint is the left endpoint exactly when the stored
second endpoint is the cyclic right successor of the first.  For `2 < width` the two readings
agree on both storage branches.

Source: arXiv:1804.04964, Section 4, proof of Theorem 3, lines 1449--1500 of
`Papers/1804.04964/paper_normal.tex` (the edge convention of the torus seam). -/
theorem torusRightEdge_fst_eq_iff (hw : 2 < width) (q : TorusVertex width height) :
    (torusRightEdge q).val.1 = q ↔
      (torusRightEdge q).val.1.1 + 1 = (torusRightEdge q).val.2.1 := by
  have h20 : ((2 : ℕ) : ZMod width) ≠ 0 := by
    simpa using ZMod.intCast_ne_intCast_of_natAbs_sub_lt (n := width) 2 0 (by omega) (by decide)
  have hends := ManyBody.Edge.ofAdj_endpoints (torusGraph_adj_right q.1 q.2)
  simp only [Prod.mk.eta] at hends
  rcases hends with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · -- Stored in the natural cyclic order.
    have h1' : (torusRightEdge q).val.1 = q := h1
    have h2' : (torusRightEdge q).val.2 = (q.1 + 1, q.2) := h2
    refine iff_of_true h1' ?_
    rw [h1', h2']
  · -- Stored with the endpoints swapped (the seam).
    have h1' : (torusRightEdge q).val.1 = (q.1 + 1, q.2) := h1
    have h2' : (torusRightEdge q).val.2 = q := h2
    refine iff_of_false ?_ ?_
    · intro hcon
      rw [h1'] at hcon
      have hx : q.1 + 1 = q.1 := congrArg Prod.fst hcon
      exact one_ne_zero (α := ZMod width)
        (add_left_cancel (a := q.1) (b := (1 : ZMod width)) (c := 0) (by rw [add_zero]; exact hx))
    · intro hcon
      rw [h1', h2'] at hcon
      have hx : q.1 + 1 + 1 = q.1 := hcon
      refine h20 (add_left_cancel (a := q.1) (b := ((2 : ℕ) : ZMod width)) (c := 0) ?_)
      calc
        q.1 + ((2 : ℕ) : ZMod width) = q.1 + 1 + 1 := by ring
        _ = q.1 + 0 := by rw [hx, add_zero]

/-- At an up edge, the stored first endpoint is the lower endpoint exactly when the stored second
endpoint is the cyclic upper successor of the first.  The vertical counterpart of
`torusRightEdge_fst_eq_iff`.

Source: arXiv:1804.04964, Section 4, proof of Theorem 3, lines 1449--1500 of
`Papers/1804.04964/paper_normal.tex`. -/
theorem torusUpEdge_fst_eq_iff (hh : 2 < height) (q : TorusVertex width height) :
    (torusUpEdge q).val.1 = q ↔
      (torusUpEdge q).val.1.2 + 1 = (torusUpEdge q).val.2.2 := by
  have h20 : ((2 : ℕ) : ZMod height) ≠ 0 := by
    simpa using ZMod.intCast_ne_intCast_of_natAbs_sub_lt (n := height) 2 0 (by omega) (by decide)
  have hends := ManyBody.Edge.ofAdj_endpoints (torusGraph_adj_up q.1 q.2)
  simp only [Prod.mk.eta] at hends
  rcases hends with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have h1' : (torusUpEdge q).val.1 = q := h1
    have h2' : (torusUpEdge q).val.2 = (q.1, q.2 + 1) := h2
    refine iff_of_true h1' ?_
    rw [h1', h2']
  · have h1' : (torusUpEdge q).val.1 = (q.1, q.2 + 1) := h1
    have h2' : (torusUpEdge q).val.2 = q := h2
    refine iff_of_false ?_ ?_
    · intro hcon
      rw [h1'] at hcon
      have hy : q.2 + 1 = q.2 := congrArg Prod.snd hcon
      exact one_ne_zero (α := ZMod height)
        (add_left_cancel (a := q.2) (b := (1 : ZMod height)) (c := 0) (by rw [add_zero]; exact hy))
    · intro hcon
      rw [h1', h2'] at hcon
      have hy : q.2 + 1 + 1 = q.2 := hcon
      refine h20 (add_left_cancel (a := q.2) (b := ((2 : ℕ) : ZMod height)) (c := 0) ?_)
      calc
        q.2 + ((2 : ℕ) : ZMod height) = q.2 + 1 + 1 := by ring
        _ = q.2 + 0 := by rw [hy, add_zero]

end PEPS
end TNLean
