/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TNLean.PEPS.FundamentalTheorem.Injective.GaugeAction
public import TNLean.PEPS.FundamentalTheorem.Normal.NormalComparisonScalar
public import TNLean.PEPS.FundamentalTheorem.Normal.NormalEdgeGauge
public import TNLean.PEPS.FundamentalTheorem.Normal.NormalEdgeGaugeFamily
public import TNLean.PEPS.Injectivity.Normal.NormalSquareComparisonRegion
public import TNLean.PEPS.Injectivity.Region.UnionClosure
import TNLean.PEPS.FundamentalTheorem.Normal.NormalBondDimension
import TNLean.PEPS.FundamentalTheorem.Normal.RegionInsertion.GaugeInjectivityBoundaryCoupling
import TNLean.PEPS.FundamentalTheorem.Normal.RegionInsertion.ProportionalityFromAbsorbed
import TNLean.PEPS.FundamentalTheorem.Normal.RegionInsertion.ScalarExtraction

/-!
# The unconditional normal PEPS Fundamental Theorem on the open square lattice

This file assembles the unconditional interior form of the normal PEPS Fundamental Theorem on
the finite **open** `width × height` square lattice (arXiv:1804.04964, Section 3, Theorem 3,
lines 1449--1571 of `Papers/1804.04964/paper_normal.tex`): from the source hypotheses alone ---
two normal tensors with the rectangular-injectivity hypotheses
(`IsNormalSquareLatticeRectanglePEPS`), matched bond dimensions, and the same state --- it
produces a per-edge gauge family `X` with

* the bare-edge absorbed equality at every edge with interior margins, and
* at every vertex in the interior comparison window, a nonzero scalar `λ_v` with the per-vertex
  relation `A_v = λ_v · (gauge action of B at v)`.

The union closure of injective regions is derived from the nonzero bonds
(`regionInjectivityUnionClosure_of_overlap`), not assumed, and no single-vertex injectivity is
used anywhere.  This is the open-lattice analogue of the torus theorem
(`fundamentalTheorem_normalSquarePEPS`), in the scope the open blocking geometry supports.

**Scope restriction (interior window, per-vertex scalars):** the conclusion is restricted in
two ways relative to the source's Theorem 3, which concerns the torus; see
`docs/paper-gaps/peps_normal_ft_section3_route.tex`, Section "Blocking around an edge".

1. *Interior window.*  The open lattice's translated blocking frames require interior margins,
   so the absorbed equality reaches only the interior edges and the comparison pair only the
   offsets of `IsNormalSquareComparisonWindow` (`4 ≤ x ≤ width - 9`, `4 ≤ y ≤ height - 9`).
   Vertices near the lattice boundary are not reached: the boundary edges of any comparison
   region adjacent to them lie outside the interior margins.  On the torus every edge is a
   translate of a reference edge, so no such window appears there.

2. *Per-vertex scalars.*  The scalars `λ_v` of distinct vertices are not asserted equal, and no
   product condition `λ^{n·m} = 1` is asserted.  The source's single `λ` comes from translation
   invariance of the tensors, which transports one comparison pair (and its scalars) to every
   site; the open coordinate lattice carries no translations and the present development has no
   translation-invariance predicate on it, so the per-edge gauges and per-vertex scalars are
   chosen independently.  A single `λ` is in fact false without a translation-invariance
   hypothesis: rescaling `A`'s components at two interior vertices by `μ` and `μ⁻¹` preserves
   the state and the rectangular injectivity but separates the two scalars.

**Local fix (nonzero virtual spaces):** the source treats the virtual bond spaces as nonzero
(arXiv:1804.04964, lines 582 and 1037 of `Papers/1804.04964/paper_normal.tex`) without listing
this among the hypotheses of Theorem 3.  The tensor hypothesis
`IsNormalSquareLatticeRectanglePEPS` carries it as the field `bondDim_pos`, so the final
theorem states no separate positivity hypothesis.  The interior steps before it take the
rectangle hypotheses as region data and receive the positivity from that theorem.  Documented
in `docs/paper-gaps/peps_injective_ft_section3_route.tex`.

The open lattice carries no translation automorphisms: partial translations are
not graph automorphisms, so `IsTorusTranslationInvariant` has no open-lattice
analogue.  The blocking data
(`exists_blockingData_of_normalSquareInteriorEdge`) exist at interior edges only, and
their gauges are chosen independently; the reduction to one matrix per
orientation class has no derivation without a translation-invariance predicate.
The per-vertex relation is well formed at boundary vertices (the local virtual
configuration ranges over the existing incident edges only) but not derivable
there, the comparison regions' boundary edges falling outside the interior
margins.

## References

* [Molnár, Garre-Rubio, Pérez-García, Schuch, Cirac, *Normal projected entangled pair states
  generating the same state*, arXiv:1804.04964, Section 3, Theorem 3, lines 1449--1571 of
  `Papers/1804.04964/paper_normal.tex`](https://arxiv.org/abs/1804.04964)
-/

@[expose] public section

open ManyBody (Edge SquareLatticeVertex horizontalSquareLatticeEdge_eq_rightEdge squareLatticeGraph
  squareLatticeUpEdge verticalSquareLatticeEdge_eq_upEdge)

open scoped BigOperators Matrix

namespace TNLean
namespace PEPS

/- Sealing `gaugeVertex` (file-locally irreducible) keeps the statements below within the
default elaboration budget.  Elaborating `reindexTensor (applyGauge B X) hbond` checks
`(applyGauge B X).bondDim ≡ B.bondDim`; before reducing the projection, the unifier first
attempts the structure congruence `applyGauge B X ≡ B`, whose component comparison unfolds the
`gaugeVertex` sums over `Finset.univ` of the concrete `Fin width × Fin height` lattice — a
reduction that runs deep into the `List.finRange`/`Multiset.product` evaluation before sticking
on the variable `width` and `height`, far past the heartbeat budget (the torus lattice `ZMod`
coordinates stick immediately, which is why the torus assembly needs no seal).  With
`gaugeVertex` irreducible the doomed congruence fails at once and the projection reduces
normally.  All proofs below treat `gaugeVertex` as opaque, so nothing else changes. -/
seal gaugeVertex

variable {width height d : ℕ}

/-- A normal PEPS tensor on the open square lattice in the setting of Theorem 3: every
contiguous `2 × 3` and `3 × 2` rectangle is injective, and every virtual bond space is
nonzero.  The rectangle fields are the region-family hypothesis
`NormalSquareLatticeRectangleInjectivityHypotheses` read for the injective regions of the
tensor.

The field `bondDim_pos` is the nonzero virtual-space convention of the module docstring.

Source: arXiv:1804.04964, Section 3, Theorem 3, lines 1453--1454 of
`Papers/1804.04964/paper_normal.tex` ("two normal 2D PEPS tensors such that every `2 × 3`
and `3 × 2` region is injective"), with normality as defined at line 1318. -/
structure IsNormalSquareLatticeRectanglePEPS (A : Tensor (squareLatticeGraph width height) d) :
    Prop extends NormalSquareLatticeRectangleInjectivityHypotheses
      (regionInjectivityDataOf (G := squareLatticeGraph width height) A) where
  /-- Every virtual bond space is nonzero: the source's bond spaces are nonzero throughout
  (arXiv:1804.04964, lines 582 and 1037 of `Papers/1804.04964/paper_normal.tex`); the
  convention is recorded in `docs/paper-gaps/peps_injective_ft_section3_route.tex`. -/
  bondDim_pos : ∀ e : Edge (squareLatticeGraph width height), 0 < A.bondDim e

/-- **The blocking datum at an interior edge.** Around an edge with interior margins, a
region-injectivity predicate that is closed under unions and holds on the source rectangles
admits three injective regions partitioning the lattice, whose first two meet along that edge
only. The horizontal frame has offset `(x-1, y-2)` and the vertical frame `(x-2, y-1)`.

Source: arXiv:1804.04964, Section 3, proof of Theorem 3, lines 1449--1500 of
`Papers/1804.04964/paper_normal.tex`. -/
theorem exists_blockingData_of_normalSquareInteriorEdge
    {κ : RegionInjectivityData (SquareLatticeVertex width height)}
    (h : NormalSquareLatticeRectangleInjectivityHypotheses κ)
    (hUnion : RegionInjectivityUnionClosure κ)
    (A : Tensor (squareLatticeGraph width height) d)
    (e : Edge (squareLatticeGraph width height)) (he : NormalSquareInteriorEdgeDatum e) :
    ∃ D : NormalEdgeBlockingData κ (squareLatticeGraph width height) e,
      ∀ g, IsCrossingEdge (G := squareLatticeGraph width height) A D.red D.blue g ↔ g = e := by
  rcases he with ⟨hEdge, hx3, hx7, hy4, hy6⟩ | ⟨hEdge, hx4, hx6, hy3, hy7⟩
  · have heq : normalSquareHorizontalTranslatedEdge
        (e.val.1.1.val - 1) (e.val.1.2.val - 2) (by omega) (by omega) = e := by
      rw [normalSquareHorizontalTranslatedEdge_sub_eq_rightEdge
        (by omega) (by omega) (by omega) (by omega)]
      exact (horizontalSquareLatticeEdge_eq_rightEdge e hEdge).symm
    have hD : ∃ D : NormalEdgeBlockingData κ (squareLatticeGraph width height)
        (normalSquareHorizontalTranslatedEdge
          (e.val.1.1.val - 1) (e.val.1.2.val - 2) (by omega) (by omega)),
        ∀ g, IsCrossingEdge (G := squareLatticeGraph width height) A D.red D.blue g ↔
          g = normalSquareHorizontalTranslatedEdge
            (e.val.1.1.val - 1) (e.val.1.2.val - 2) (by omega) (by omega) :=
      ⟨normalSquareHorizontalTranslatedEdge_blockingDatum_interior h hUnion
        (by omega) (by omega) (by omega) (by omega),
        isCrossingEdge_normalSquareHorizontalTranslatedEdge A (by omega) (by omega)⟩
    rwa [heq] at hD
  · have heq : normalSquareVerticalTranslatedEdge
        (e.val.1.1.val - 2) (e.val.1.2.val - 1) (by omega) (by omega) = e := by
      rw [normalSquareVerticalTranslatedEdge_sub_eq_upEdge
        (by omega) (by omega) (by omega) (by omega)]
      exact (verticalSquareLatticeEdge_eq_upEdge e hEdge).symm
    have hD : ∃ D : NormalEdgeBlockingData κ (squareLatticeGraph width height)
        (normalSquareVerticalTranslatedEdge
          (e.val.1.1.val - 2) (e.val.1.2.val - 1) (by omega) (by omega)),
        ∀ g, IsCrossingEdge (G := squareLatticeGraph width height) A D.red D.blue g ↔
          g = normalSquareVerticalTranslatedEdge
            (e.val.1.1.val - 2) (e.val.1.2.val - 1) (by omega) (by omega) :=
      ⟨normalSquareVerticalTranslatedEdge_blockingDatum_interior h hUnion
        (by omega) (by omega) (by omega) (by omega),
        isCrossingEdge_normalSquareVerticalTranslatedEdge A (by omega) (by omega)⟩
    rwa [heq] at hD

/-- The rectangle hypotheses and union closure for the regions injective for both tensors. -/
theorem normalSquareRectangle_pair {A B : Tensor (squareLatticeGraph width height) d}
    (hA : NormalSquareLatticeRectangleInjectivityHypotheses
            (regionInjectivityDataOf (G := squareLatticeGraph width height) A))
    (hB : NormalSquareLatticeRectangleInjectivityHypotheses
            (regionInjectivityDataOf (G := squareLatticeGraph width height) B))
    (hposA : ∀ g : Edge (squareLatticeGraph width height), 0 < A.bondDim g)
    (hposB : ∀ g : Edge (squareLatticeGraph width height), 0 < B.bondDim g) :
    NormalSquareLatticeRectangleInjectivityHypotheses
        (regionInjectivityDataPair
          (regionInjectivityDataOf (G := squareLatticeGraph width height) A)
          (regionInjectivityDataOf (G := squareLatticeGraph width height) B)) ∧
      RegionInjectivityUnionClosure (regionInjectivityDataPair
        (regionInjectivityDataOf (G := squareLatticeGraph width height) A)
        (regionInjectivityDataOf (G := squareLatticeGraph width height) B)) :=
  ⟨⟨fun R hR ↦ ⟨hA.twoByThree_injective R hR, hB.twoByThree_injective R hR⟩,
    fun R hR ↦ ⟨hA.threeByTwo_injective R hR, hB.threeByTwo_injective R hR⟩⟩,
    regionInjectivityUnionClosure_pair (regionInjectivityUnionClosure_of_overlap A hposA)
      (regionInjectivityUnionClosure_of_overlap B hposB)⟩

/-- **Per-edge bond dimension equality at interior edges from rectangular injectivity.**

For two tensors on the open square lattice with the rectangular-injectivity hypotheses and
positive bonds, the bond dimensions of `A` and `B` agree at every edge with interior margins.
The equality follows from the one-edge blocking data built from the rectangular injectivity
(the source's Lemma `inj_isomorph`, lines 560--583 of `Papers/1804.04964/paper_normal.tex`),
together with the same-state and positive-bond assumptions.

Source: arXiv:1804.04964, Section 3, lines 560--583 and 1407--1500 of
`Papers/1804.04964/paper_normal.tex`. -/
theorem bondDim_apply_eq_of_normalSquareInteriorEdge
    (A B : Tensor (squareLatticeGraph width height) d)
    (hAr : NormalSquareLatticeRectangleInjectivityHypotheses
            (regionInjectivityDataOf (G := squareLatticeGraph width height) A))
    (hBr : NormalSquareLatticeRectangleInjectivityHypotheses
            (regionInjectivityDataOf (G := squareLatticeGraph width height) B))
    (hAB : SameState A B)
    (hposA : ∀ g : Edge (squareLatticeGraph width height), 0 < A.bondDim g)
    (hposB : ∀ g : Edge (squareLatticeGraph width height), 0 < B.bondDim g)
    (e : Edge (squareLatticeGraph width height))
    (he : NormalSquareInteriorEdgeDatum e) :
    A.bondDim e = B.bondDim e := by
  obtain ⟨h, hU⟩ := normalSquareRectangle_pair hAr hBr hposA hposB
  obtain ⟨D, hsingle⟩ := exists_blockingData_of_normalSquareInteriorEdge h hU A e he
  exact bondDim_apply_eq_of_blockingData D.pairLeft D.pairRight rfl rfl hAB hposA hposB hsingle

/-- **Unconditional normal PEPS Fundamental Theorem on the open square lattice (interior
window).**

For two normal tensors on the open `width × height` square lattice with the
rectangular-injectivity hypotheses (`IsNormalSquareLatticeRectanglePEPS`), matched bond
dimensions, and the same state, there is a per-edge
gauge family `X` over the second tensor's bonds such that

* the bare-edge absorbed equality holds at every edge with interior margins: inserting `N` on
  `A`'s edge matches inserting the reindexed `N` on `applyGauge B X`'s edge, for every global
  physical configuration; and
* every vertex `v` in the interior comparison window carries a nonzero scalar `λ_v` with
  `A_v = λ_v · (gauge action of B at v)` on every local virtual configuration and physical
  index.

The union closure of injective regions is derived from the nonzero bonds; the comparison pair
at `v` is the `3 × 3` square at `v` minus its corner and the completed square, whose
proportionality scalars `c_R`, `c_S` give `λ_v = c_S / c_R` by the inserted-site scalar
extraction.

**Scope restriction (interior window, per-vertex scalars):** the absorbed equality is asserted
on interior edges only, the per-vertex relation on window vertices only, and the scalars of
distinct vertices are not asserted equal (no `λ^{n·m} = 1`); see the module docstring.
The source's Theorem 3 obtains the single `λ` from translation invariance, which
the open coordinate lattice does not encode.

Source: arXiv:1804.04964, Section 3, Theorem 3, lines 1449--1571 of
`Papers/1804.04964/paper_normal.tex`. -/
theorem fundamentalTheorem_normalSquarePEPS_unconditional
    (A B : Tensor (squareLatticeGraph width height) d)
    (hA : IsNormalSquareLatticeRectanglePEPS A) (hB : IsNormalSquareLatticeRectanglePEPS B)
    (hbond : A.bondDim = B.bondDim) (hAB : SameState A B) :
    ∃ X : (e : Edge (squareLatticeGraph width height)) → GL (Fin (B.bondDim e)) ℂ,
      (∀ e : Edge (squareLatticeGraph width height),
        NormalSquareInteriorEdgeDatum e →
        ∀ (σ : SquareLatticeVertex width height → Fin d)
          (N : Matrix (Fin (A.bondDim e)) (Fin (A.bondDim e)) ℂ),
          edgeInsertedCoeff (G := squareLatticeGraph width height) A e σ N =
            edgeInsertedCoeff (G := squareLatticeGraph width height) (applyGauge B X) e σ
              (Matrix.reindexAlgEquiv ℂ ℂ (finCongr (congr_fun hbond e)) N)) ∧
      ∀ v : SquareLatticeVertex width height,
        IsNormalSquareComparisonWindow width height v.1.val v.2.val →
        ∃ lam : ℂ, lam ≠ 0 ∧
          ∀ (η : (ie : IncidentEdge (squareLatticeGraph width height) v) →
              Fin (A.bondDim ie.val))
            (σ : Fin d),
            A.component v η σ =
              lam * gaugeVertex B X v (fun ie => Fin.cast (congr_fun hbond ie.val) (η ie)) σ := by
  classical
  have hposA := hA.bondDim_pos
  have hposB := hB.bondDim_pos
  obtain ⟨h, hU⟩ := normalSquareRectangle_pair
    hA.toNormalSquareLatticeRectangleInjectivityHypotheses
    hB.toNormalSquareLatticeRectangleInjectivityHypotheses hposA hposB
  -- Each interior edge receives its own absorbing gauge, every other edge the identity.
  have hsel : ∀ e : Edge (squareLatticeGraph width height),
      ∃ Ze : GL (Fin (B.bondDim e)) ℂ, NormalSquareInteriorEdgeDatum e →
        ∀ X : (g : Edge (squareLatticeGraph width height)) → GL (Fin (B.bondDim g)) ℂ,
          X e = Ze →
          ∀ (σ : SquareLatticeVertex width height → Fin d)
            (N : Matrix (Fin (A.bondDim e)) (Fin (A.bondDim e)) ℂ),
            edgeInsertedCoeff (G := squareLatticeGraph width height) A e σ N =
              edgeInsertedCoeff (G := squareLatticeGraph width height) (applyGauge B X) e σ
                (Matrix.reindexAlgEquiv ℂ ℂ (finCongr (congr_fun hbond e)) N) := by
    intro e
    by_cases he : NormalSquareInteriorEdgeDatum e
    · obtain ⟨D, hsingle⟩ := exists_blockingData_of_normalSquareInteriorEdge h hU A e he
      obtain ⟨Ze, hZe⟩ := exists_absorbingGauge_of_pairBlockingDatum A B D hsingle
        hbond hAB hposA hposB
      exact ⟨Ze, fun _ ↦ hZe⟩
    · exact ⟨1, fun hcon ↦ absurd hcon he⟩
  choose X hX using hsel
  have hedge := fun e he ↦ hX e he X rfl
  refine ⟨X, hedge, fun v hwin ↦ ?_⟩
  have hins := insert_normalSquareComparisonRegion v
  obtain ⟨ha4, haw, hb4, hbh⟩ := id hwin
  refine exists_vertexScalar_of_comparisonRegion A B
    (notMem_normalSquareComparisonRegion v)
    (h.comparisonRegion_injective hU (by omega) (by omega))
    (h.compl_comparisonRegion_injective hU (by omega) (by omega) (by omega) (by omega))
    (hins ▸ h.comparisonSquare_injective hU (by omega) (by omega))
    (hins ▸ h.compl_comparisonSquare_injective hU (by omega) (by omega) (by omega) (by omega))
    hbond hAB hposA X fun e he ↦ hedge e ?_
  rw [hins] at he
  exact he.elim (normalSquareInteriorEdgeDatum_of_boundary_comparisonRegion hwin)
    (normalSquareInteriorEdgeDatum_of_boundary_comparisonSquare hwin)

end PEPS
end TNLean
