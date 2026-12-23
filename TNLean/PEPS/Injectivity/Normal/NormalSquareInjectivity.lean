/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.PEPS.Injectivity.Region.OverlapUnion
import TNLean.PEPS.Injectivity.Region.UnionClosure
import QICLean.ManyBody.Sites.Lattice.Square
import TNLean.PEPS.Injectivity.Normal.NormalBlocking
import TNLean.PEPS.Graph.Torus.TorusRectangleRegion

/-!
# Square-lattice region injectivity from the overlapping union lemma

Theorem 3 of arXiv:1804.04964 assumes that every contiguous `2×3` and `3×2` region of a normal
square-lattice PEPS is injective, and then obtains the injectivity of larger regions "by
repeatedly applying the union lemma". For a PEPS tensor with positive bond dimensions, the
union of two injective regions is injective without any disjointness
(`regionBlockedTensorInjective_union_overlap`); this file iterates that lemma over a finite
family and applies it to the displayed regions `R` and `S`.

## References

* [Molnár, Garre-Rubio, Pérez-García, Schuch, Cirac, *Normal projected
  entangled pair states generating the same state*, arXiv:1804.04964,
  Section 3, Lemma `injective_union` and Theorem 3, lines 1322--1443 of
  `Papers/1804.04964/paper_normal.tex`](https://arxiv.org/abs/1804.04964)

## Normal PEPS tensors on the torus with injective rectangles

Theorem 3 of arXiv:1804.04964 concerns two normal PEPS tensors on the torus such that every
contiguous `2 × 3` and `3 × 2` region is injective.  This file states that tensor hypothesis,
`IsNormalTorusRectanglePEPS`, and derives from it the union closure of injective regions (the
source's Lemma `injective_union`).  It sits below both the existence statement of Theorem 3
and its uniqueness clause, so that both state the same tensor hypothesis.

**Local fix (nonzero virtual spaces):** the source treats the virtual bond spaces as nonzero
(arXiv:1804.04964, lines 582 and 1037 of `Papers/1804.04964/paper_normal.tex`) without listing
this among the hypotheses of Theorem 3.  Injectivity does not imply it: zero-dimensional bonds
can make every relevant local domain empty, so injectivity holds vacuously.  The structure
`IsNormalTorusRectanglePEPS` carries the convention as the field `bondDim_pos`.  Documented in
`docs/paper-gaps/peps_injective_ft_section3_route.tex`.

### References

* [Molnár, Garre-Rubio, Pérez-García, Schuch, Cirac, *Normal projected entangled pair states
  generating the same state*, arXiv:1804.04964, Section 3, Lemma `injective_union` and
  Theorem 3, lines 1322--1471 of
  `Papers/1804.04964/paper_normal.tex`](https://arxiv.org/abs/1804.04964)
-/

section

open ManyBody (Edge SquareLatticeVertex)

open scoped BigOperators

namespace TNLean
namespace PEPS

variable {V : Type*} [Fintype V] [DecidableEq V] [LinearOrder V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
variable {A : Tensor G d}

/-! ### The finite overlapping union -/

/-- **The finite union of injective regions is injective.** For a nonempty finite
family of regions whose blocked tensors are each injective, and with every virtual
bond dimension positive, the blocked tensor of their union is injective.

This is the finite iteration of the overlapping union lemma
`regionBlockedTensorInjective_union_overlap`.  Unlike the disjoint iteration
`regionBlockedTensorInjective_biUnion_disjoint`, it needs no disjointness on the
family: the binary overlapping lemma carries through directly.  It is the
"repeatedly applying the union lemma" step used in the source proof, where the
displayed regions are presented as unions of overlapping injective rectangles.

Source: arXiv:1804.04964, Section 3, Lemma `injective_union` and the examples
following it, lines 1322--1430 of `Papers/1804.04964/paper_normal.tex`. -/
theorem regionBlockedTensorInjective_biUnion_overlap {ι : Type*}
    {s : Finset ι} (hs : s.Nonempty) (R : ι → Finset V)
    (hR : ∀ i ∈ s, RegionBlockedTensorInjective (G := G) A (R i))
    (hpos : ∀ eg : Edge G, 0 < A.bondDim eg) :
    RegionBlockedTensorInjective (G := G) A (s.biUnion R) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => simpa using hR i (by simp)
  | cons i t hi _ ih =>
      rw [Finset.cons_eq_insert, Finset.biUnion_insert]
      exact regionBlockedTensorInjective_union_overlap
        (hR i (by simp)) (ih fun j hj => hR j (by simp [hj])) hpos

end PEPS
end TNLean

/-! ### Faithful injectivity of the displayed square-lattice regions -/

namespace TNLean
namespace PEPS

variable {width height : ℕ}
variable {G : SimpleGraph (SquareLatticeVertex width height)} [DecidableRel G.Adj]
variable {d : ℕ} {A : Tensor G d}

/-- **Region `R` is injective from rectangular injectivity alone.** If a normal
square-lattice PEPS tensor has positive bond dimensions and every contiguous
`2×3` and `3×2` rectangle is blocked-tensor injective, then the displayed
region `R` is blocked-tensor injective.

This is the faithful square-lattice instance of the source claim that `R` is a
union of smaller injective rectangles, with the union closure discharged by the
overlapping union lemma rather than by single-vertex injectivity.

Source: arXiv:1804.04964, Section 3, proof of Theorem 3, lines 1407--1430 of
`Papers/1804.04964/paper_normal.tex`. -/
theorem regionBlockedTensorInjective_normalSquareRegionR
    (h : NormalSquareLatticeRectangleInjectivityHypotheses
      (regionInjectivityDataOf (G := G) A))
    (hpos : ∀ e : Edge G, 0 < A.bondDim e)
    {xStart yStart : ℕ} (hx : xStart + 3 ≤ width) (hy : yStart + 3 ≤ height) :
    RegionBlockedTensorInjective (G := G) A
      (normalSquareRegionR xStart yStart) :=
  h.regionR_injective_of_union (regionInjectivityUnionClosure_of_overlap A hpos) hx hy

/-- **Region `S` is injective from rectangular injectivity alone.** If a normal
square-lattice PEPS tensor has positive bond dimensions and every contiguous
`2×3` and `3×2` rectangle is blocked-tensor injective, then the displayed
region `S` is blocked-tensor injective.

This is the faithful square-lattice instance of the source claim that `S` is a
union of smaller injective rectangles, with the union closure discharged by the
overlapping union lemma rather than by single-vertex injectivity.

Source: arXiv:1804.04964, Section 3, proof of Theorem 3, lines 1407--1430 of
`Papers/1804.04964/paper_normal.tex`. -/
theorem regionBlockedTensorInjective_normalSquareRegionS
    (h : NormalSquareLatticeRectangleInjectivityHypotheses
      (regionInjectivityDataOf (G := G) A))
    (hpos : ∀ e : Edge G, 0 < A.bondDim e)
    {xStart yStart : ℕ} (hx : xStart + 3 ≤ width) (hy : yStart + 3 ≤ height) :
    RegionBlockedTensorInjective (G := G) A
      (normalSquareRegionS xStart yStart) :=
  h.regionS_injective_of_union (regionInjectivityUnionClosure_of_overlap A hpos) hx hy

end PEPS
end TNLean

end

section

open ManyBody (Edge)

namespace TNLean
namespace PEPS

variable {width height d : ℕ} [NeZero width] [NeZero height]
  [Fact (1 < width)] [Fact (1 < height)]

/-- A normal PEPS tensor on the torus in the setting of Theorem 3: every contiguous `2 × 3`
and `3 × 2` rectangle is injective, and every virtual bond space is nonzero.  The rectangle
fields are the region-family hypothesis `NormalTorusRectangleInjectivityHypotheses` read for
the injective regions of the tensor.

The field `bondDim_pos` is the nonzero virtual-space convention of the module docstring.

Source: arXiv:1804.04964, Section 3, Theorem 3, lines 1453--1454 of
`Papers/1804.04964/paper_normal.tex` ("two normal 2D PEPS tensors such that every `2 × 3`
and `3 × 2` region is injective"), with normality as defined at line 1318. -/
structure IsNormalTorusRectanglePEPS (A : Tensor (torusGraph width height) d) : Prop
    extends NormalTorusRectangleInjectivityHypotheses
      (regionInjectivityDataOf (G := torusGraph width height) A) where
  /-- Every virtual bond space is nonzero: the source's bond spaces are nonzero throughout
  (arXiv:1804.04964, lines 582 and 1037 of `Papers/1804.04964/paper_normal.tex`); the
  convention is recorded in `docs/paper-gaps/peps_injective_ft_section3_route.tex`. -/
  bondDim_pos : ∀ e : Edge (torusGraph width height), 0 < A.bondDim e

/-- The union closure of injective regions of a normal torus tensor, from its nonzero
bonds (the source's Lemma `injective_union`, lines 1322--1404 of
`Papers/1804.04964/paper_normal.tex`). -/
theorem IsNormalTorusRectanglePEPS.unionClosure {A : Tensor (torusGraph width height) d}
    (hA : IsNormalTorusRectanglePEPS A) :
    RegionInjectivityUnionClosure (regionInjectivityDataOf (G := torusGraph width height) A) :=
  regionInjectivityUnionClosure_of_overlap A hA.bondDim_pos

end PEPS
end TNLean

end
