/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Graph.Region.InjectiveRegion
public import TNLean.PEPS.Graph.Torus.TorusTranslation
public import Mathlib.Data.ZMod.Basic

/-!
# Contiguous coordinate rectangles on the discrete torus

The translationally invariant normal PEPS theorem (arXiv:1804.04964, Section 3, proof of
Theorem 3) assumes that every contiguous $2\times3$ and $3\times2$ block of the lattice is
injective.  On the discrete torus the contiguous block at coordinate origin `(xStart, yStart)`
with side lengths `(xLen, yLen)` is the set of vertices whose coordinate values lie in the
half-open coordinate intervals `[xStart, xStart + xLen)` and `[yStart, yStart + yLen)`, read
through the value embedding `ZMod.val`.  When the offsets and lengths avoid wraparound
(`xStart + xLen ≤ width`, `yStart + yLen ≤ height`), this is exactly the contiguous block; the
full-coordinate band (length `width` or `height`) is the whole coordinate range, which the value
embedding covers without wraparound.

These torus rectangles are the wraparound-avoiding analogue of the open-lattice contiguous
rectangles of `TNLean/PEPS/Injectivity/Normal/NormalBlocking.lean`.

The seam-wrapping cyclic rectangle `torusArcRectangle` reads its columns and rows
through the cyclic distance from a base vertex.

## References

* [Molnár, Garre-Rubio, Pérez-García, Schuch, Cirac, *Normal projected entangled pair states
  generating the same state*, arXiv:1804.04964, Section 4, proof of Theorem 3, lines 1407--1452 of
  `Papers/1804.04964/paper_normal.tex`](https://arxiv.org/abs/1804.04964)
-/

@[expose] public section

namespace TNLean
namespace PEPS

/-- A positive natural number strictly below `N` has nonzero image in `ZMod N`. -/
theorem zmod_natCast_ne_zero_of_lt {N k : ℕ} [NeZero N] (hk0 : 0 < k) (hkl : k < N) :
    (k : ZMod N) ≠ 0 := by
  intro h
  have hdvd := (ZMod.natCast_eq_zero_iff k N).mp h
  have hle := Nat.le_of_dvd hk0 hdvd
  omega

variable {width height : ℕ} [NeZero width] [NeZero height]

/-! ### The torus contiguous rectangle -/

/-- A contiguous coordinate rectangle on the discrete torus: the vertices whose coordinate values
lie in the half-open coordinate intervals `[xStart, xStart + xLen)` and `[yStart, yStart + yLen)`.

When the offsets and lengths avoid wraparound (`xStart + xLen ≤ width`, `yStart + yLen ≤ height`)
this is the contiguous block at `(xStart, yStart)`; a full-coordinate band (length `width` or
`height`) is the whole coordinate range, which the value embedding covers without wraparound.

Source: arXiv:1804.04964, Section 4, proof of Theorem 3, lines 1407--1452 of
`Papers/1804.04964/paper_normal.tex`. -/
def torusContiguousRectangle (xStart yStart xLen yLen : ℕ) :
    Finset (TorusVertex width height) :=
  Finset.univ.filter fun v =>
    xStart ≤ v.1.val ∧ v.1.val < xStart + xLen ∧
      yStart ≤ v.2.val ∧ v.2.val < yStart + yLen

@[simp] theorem mem_torusContiguousRectangle (xStart yStart xLen yLen : ℕ)
    (v : TorusVertex width height) :
    v ∈ torusContiguousRectangle xStart yStart xLen yLen ↔
      xStart ≤ v.1.val ∧ v.1.val < xStart + xLen ∧
        yStart ≤ v.2.val ∧ v.2.val < yStart + yLen := by
  simp [torusContiguousRectangle]

/-! ### Contiguous-rectangle shape predicates -/

/-- Contiguous torus rectangles of width two and height three.

Source: arXiv:1804.04964, Section 4, proof of Theorem 3, lines 1407--1452 of
`Papers/1804.04964/paper_normal.tex`, where the theorem assumes injectivity for contiguous
$2\times3$ rectangular blocks. -/
def IsTwoByThreeContiguousTorusRectangle
    (R : Finset (TorusVertex width height)) : Prop :=
  ∃ xStart yStart : ℕ,
    xStart + 2 ≤ width ∧ yStart + 3 ≤ height ∧
      R = torusContiguousRectangle xStart yStart 2 3

/-- Contiguous torus rectangles of width three and height two.

Source: arXiv:1804.04964, Section 4, proof of Theorem 3, lines 1407--1452 of
`Papers/1804.04964/paper_normal.tex`, where the theorem assumes injectivity for contiguous
$3\times2$ rectangular blocks. -/
def IsThreeByTwoContiguousTorusRectangle
    (R : Finset (TorusVertex width height)) : Prop :=
  ∃ xStart yStart : ℕ,
    xStart + 3 ≤ width ∧ yStart + 2 ≤ height ∧
      R = torusContiguousRectangle xStart yStart 3 2

/-- A bounded contiguous torus rectangle of width two and height three has the $2\times3$ source
shape.

Source: arXiv:1804.04964, Section 4, proof of Theorem 3, lines 1407--1452 of
`Papers/1804.04964/paper_normal.tex`. -/
theorem isTwoByThreeContiguousTorusRectangle_of_bounds
    {xStart yStart : ℕ} (hx : xStart + 2 ≤ width) (hy : yStart + 3 ≤ height) :
    IsTwoByThreeContiguousTorusRectangle
      (torusContiguousRectangle xStart yStart 2 3 : Finset (TorusVertex width height)) :=
  ⟨xStart, yStart, hx, hy, rfl⟩

/-! ### The torus rectangular-injectivity hypotheses -/

/-- The coordinate rectangular-injectivity hypotheses on the discrete torus: every contiguous
$2\times3$ and $3\times2$ block is injective.  This is the torus specialization of the abstract
region-injectivity hypotheses to the vertex set `TorusVertex width height`, matching the
open-lattice `NormalSquareLatticeRectangleInjectivityHypotheses`.

Source: arXiv:1804.04964, Section 4, Theorem 3 and proof, lines 1407--1452 of
`Papers/1804.04964/paper_normal.tex`. -/
structure NormalTorusRectangleInjectivityHypotheses
    (κ : RegionInjectivityData (TorusVertex width height)) where
  /-- Every contiguous $2\times3$ coordinate rectangle is injective. -/
  twoByThree_injective :
    ∀ R : Finset (TorusVertex width height),
      IsTwoByThreeContiguousTorusRectangle R → κ.IsInjective R
  /-- Every contiguous $3\times2$ coordinate rectangle is injective. -/
  threeByTwo_injective :
    ∀ R : Finset (TorusVertex width height),
      IsThreeByTwoContiguousTorusRectangle R → κ.IsInjective R

namespace NormalTorusRectangleInjectivityHypotheses

variable {κ : RegionInjectivityData (TorusVertex width height)}

/-- A bounded contiguous $2\times3$ coordinate rectangle is injective under the torus rectangular
injectivity hypotheses.

Source: arXiv:1804.04964, Section 4, Theorem 3 and proof, lines 1407--1452 of
`Papers/1804.04964/paper_normal.tex`. -/
theorem rect23_injective
    (h : NormalTorusRectangleInjectivityHypotheses κ)
    {xStart yStart : ℕ} (hx : xStart + 2 ≤ width) (hy : yStart + 3 ≤ height) :
    κ.IsInjective
      (torusContiguousRectangle xStart yStart 2 3 : Finset (TorusVertex width height)) :=
  h.twoByThree_injective _ (isTwoByThreeContiguousTorusRectangle_of_bounds hx hy)

end NormalTorusRectangleInjectivityHypotheses

/-! ### The cyclic (seam-wrapping) torus rectangle -/

section ArcRectangle

variable {width height : ℕ} [NeZero width] [NeZero height]

/-- A cyclic coordinate rectangle on the discrete torus: the vertices whose
cyclic distances from `s` lie below `xLen` and `yLen` respectively.  Unlike
`torusContiguousRectangle`, this rectangle may wrap the seam — it is read through
`ZMod.val` cyclic distance, so the columns `[s.1, s.1 + xLen)` are taken
cyclically.

Source: arXiv:1804.04964, proof sketch at lines 2320--2445 of
`Papers/1804.04964/paper_normal.tex` (the complement bands that wrap the seam);
the filled-in derivation in `docs/paper-gaps/peps_normal_ft_2d_overlap.tex`. -/
def torusArcRectangle (s : TorusVertex width height) (xLen yLen : ℕ) :
    Finset (TorusVertex width height) :=
  Finset.univ.filter fun v => (v.1 - s.1).val < xLen ∧ (v.2 - s.2).val < yLen

@[simp] theorem mem_torusArcRectangle (s : TorusVertex width height) (xLen yLen : ℕ)
    (v : TorusVertex width height) :
    v ∈ torusArcRectangle s xLen yLen ↔
      (v.1 - s.1).val < xLen ∧ (v.2 - s.2).val < yLen := by
  simp [torusArcRectangle]

/-- Every cyclic coordinate rectangle `torusArcRectangle s w h` is the translate by
`s` of the origin coordinate rectangle `torusContiguousRectangle 0 0 w h`. -/
theorem torusArcRectangle_eq_map_origin [Fact (1 < width)] [Fact (1 < height)]
    (s : TorusVertex width height) (w h : ℕ) :
    torusArcRectangle s w h =
      Region.map (translate s.1 s.2) (torusContiguousRectangle 0 0 w h) := by
  ext v
  simp [mem_torusArcRectangle, mem_torusContiguousRectangle, mem_Region_map, translate,
    translateEquiv]

end ArcRectangle

end PEPS
end TNLean
