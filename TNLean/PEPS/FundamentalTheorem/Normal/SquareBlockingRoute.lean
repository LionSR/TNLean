/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.PEPS.FundamentalTheorem.Torus.TorusUnconditionalFundamentalTheorem
import TNLean.PEPS.FundamentalTheorem.Torus.TorusGaugeUniqueness
import TNLean.PEPS.FundamentalTheorem.Torus.TorusFourLegTransformation
import TNLean.PEPS.FundamentalTheorem.Normal.BlockingDataEdgeGauge
import TNLean.PEPS.FundamentalTheorem.Normal.RegionTransportData
import TNLean.PEPS.Injectivity.Normal.NormalPairBlocking

/-!
# Periodic square-lattice blocking, gauge absorption, and Theorem 3

This file completes the Section 3 square-lattice normal-PEPS route of arXiv:1804.04964
(`Papers/1804.04964/paper_normal.tex`, Theorem 3, lines 1449--1572) on the periodic
`width × height` square lattice (`torusGraph width height` with `width, height ≥ 7`):

1. **Every-edge periodic blocking** (`normalTorusEdgeBlockingHypotheses`,
   `normalTorusEdgeBlockingHypotheses_singleCrossing`,
   `normalTorusEdgeBlockingToInjectiveChain`): periodic translates of the seam-anchored
   reference frames give an edge-centred injective partition `(A₁, A₂, A₃)` at every edge
   with unique crossing `e`, injective coarse three-site chains, and the insertion-algebra
   isomorphism (`IsEdgeBlockedInsertionAlgebraIsomorphism`) on the distinguished coarse bond.
2. **Single-matrix horizontal and vertical gauges** (`torusEdgeGaugeOfHV`,
   `edgeGaugeAt_torusEdgeGaugeOfHV_*`, `gaugeVertex_torusEdgeGaugeOfHV_fourLeg`):
   translation-covariant gauge families correspond bijectively to pairs `(X, Y)` of one
   horizontal and one vertical matrix. At every torus site (interior or seam), the
   wraparound endpoint reversal cancels against `edgeGaugeAt`, yielding the uniform four-leg
   action `(Y on north)(Y⁻¹ on south)(X on west)(X⁻¹ on east)`.
3. **Gauge absorption and Theorem 3** (`tiNormalGaugeAbsorption`,
   `tiNormalGaugeAbsorption_unique`, `fundamentalTheorem_normalSquarePEPS`,
   `fundamentalTheorem_normalSquarePEPS_fourLeg`,
   `fundamentalTheorem_normalSquarePEPS_unique`): existence and uniqueness up to scalars of
   `(X, Y)` and `λ` with `λ^{n·m} = 1`.

**Local fix (nonzero virtual spaces):** the source treats every virtual bond space as
nonzero (`Papers/1804.04964/paper_normal.tex`, lines 582 and 1037). This convention is
carried by `IsNormalTorusRectanglePEPS.bondDim_pos`; positive physical dimension `0 < d`
and bond-dimension equality `A.bondDim = B.bondDim` are derived from it. Documented in
`docs/paper-gaps/peps_injective_ft_section3_route.tex`.

## References

* [Molnár, Garre-Rubio, Pérez-García, Schuch, Cirac, *Normal projected entangled pair
  states generating the same state*, arXiv:1804.04964, Section 3, Theorem 3, lines
  1449--1572 of `Papers/1804.04964/paper_normal.tex`](https://arxiv.org/abs/1804.04964)
-/

open ManyBody (Edge)

open scoped BigOperators Matrix

namespace TNLean
namespace PEPS

-- Comparing `(applyGauge B X).bondDim` with `B.bondDim` must not unfold the site tensors.
attribute [local irreducible] gaugeVertex

section PhysicalDimPos

variable {width height d : ℕ} [NeZero width] [NeZero height]
  [Fact (1 < width)] [Fact (1 < height)]

/-- Positive physical dimension follows from rectangular injectivity and positive bonds:
a `2 × 3` rectangle is nonempty and has a nonzero blocked vector, so `Fin d` is nonempty.

Source: arXiv:1804.04964, Section 3, Theorem 3, lines 1451--1472 of
`Papers/1804.04964/paper_normal.tex`. -/
theorem physicalDim_pos_of_isNormalTorusRectanglePEPS
    {A : Tensor (torusGraph width height) d}
    (hAn : IsNormalTorusRectanglePEPS A) (hw : 7 ≤ width) (hh : 7 ≤ height) :
    0 < d := by
  let R : Finset (TorusVertex width height) := torusContiguousRectangle 0 0 2 3
  have hmem : (0 : TorusVertex width height) ∈ R := by
    rw [mem_torusContiguousRectangle]
    change 0 ≤ (0 : ZMod width).val ∧ (0 : ZMod width).val < 0 + 2 ∧
      0 ≤ (0 : ZMod height).val ∧ (0 : ZMod height).val < 0 + 3
    simp
  have hR : RegionBlockedTensorInjective (G := torusGraph width height) A R :=
    hAn.rect23_injective (xStart := 0) (yStart := 0) (by omega) (by omega)
  have hne : regionBlockedTensorFamily (G := torusGraph width height) A R
      (fun f => ⟨0, hAn.bondDim_pos f.val⟩) ≠ 0 := hR.ne_zero _
  by_contra hd
  have hd0 : d = 0 := by omega
  apply hne
  funext τ
  have h0 : Fin d := τ ⟨0, hmem⟩
  rw [hd0] at h0
  exact h0.elim0

end PhysicalDimPos

/-! ### Periodic every-edge blocking to a three-site injective chain -/

section PeriodicEdgeBlocking

variable {width height d : ℕ} [NeZero width] [NeZero height]
  [Fact (1 < width)] [Fact (1 < height)]

private def normalEdgeBlockingDataCast {V : Type*} [Fintype V] [DecidableEq V]
    [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {A A' : Tensor G d} (hA : A' = A) {e' e : Edge G} (he : e' = e)
    (D : NormalEdgeBlockingData (regionInjectivityDataOf (G := G) A') G e') :
    NormalEdgeBlockingData (regionInjectivityDataOf (G := G) A) G e where
  red := D.red
  blue := D.blue
  complement := D.complement
  left_mem_red := he ▸ D.left_mem_red
  right_mem_blue := he ▸ D.right_mem_blue
  red_injective := hA ▸ D.red_injective
  blue_injective := hA ▸ D.blue_injective
  complement_injective := hA ▸ D.complement_injective
  red_disjoint_blue := D.red_disjoint_blue
  red_disjoint_complement := D.red_disjoint_complement
  blue_disjoint_complement := D.blue_disjoint_complement
  cover_univ := D.cover_univ

private noncomputable def torusEdgeShift (e : Edge (torusGraph width height)) :
    ZMod width × ZMod height :=
  if he : IsHorizontalTorusEdge e then
    let p := (isHorizontalTorusEdge_eq_rightEdge he).choose
    (p.1 - ((width - 5 + 1 : ℕ) : ZMod width), p.2 - ((height - 5 + 2 : ℕ) : ZMod height))
  else
    let hv := (torusEdge_horizontal_or_vertical e).resolve_left he
    let p := (isVerticalTorusEdge_eq_upEdge hv).choose
    (p.1 - ((width - 5 + 2 : ℕ) : ZMod width), p.2 - ((height - 5 + 1 : ℕ) : ZMod height))

private theorem torusEdgeShift_map_horizontal
    {e : Edge (torusGraph width height)} (he : IsHorizontalTorusEdge e) :
    ManyBody.Edge.map (translate (torusEdgeShift e).1 (torusEdgeShift e).2)
        (torusHorizontalReferenceEdge (width - 5) (height - 5)) = e := by
  let p := (isHorizontalTorusEdge_eq_rightEdge he).choose
  have hshift : torusEdgeShift e = (p.1 - ((width - 5 + 1 : ℕ) : ZMod width),
      p.2 - ((height - 5 + 2 : ℕ) : ZMod height)) := by
    simp only [torusEdgeShift, dite_eq_left he, p]
  rw [hshift, ← translateEdge_eq_map, torusHorizontalReferenceEdge, translateEdge_torusRightEdge]
  conv_rhs => rw [(isHorizontalTorusEdge_eq_rightEdge he).choose_spec]
  congr 1; apply Prod.ext <;> simp [p]

private theorem torusEdgeShift_map_vertical
    {e : Edge (torusGraph width height)} (he : ¬ IsHorizontalTorusEdge e) :
    ManyBody.Edge.map (translate (torusEdgeShift e).1 (torusEdgeShift e).2)
        (torusVerticalReferenceEdge (width - 5) (height - 5)) = e := by
  have hv : IsVerticalTorusEdge e := (torusEdge_horizontal_or_vertical e).resolve_left he
  let p := (isVerticalTorusEdge_eq_upEdge hv).choose
  have hshift : torusEdgeShift e = (p.1 - ((width - 5 + 2 : ℕ) : ZMod width),
      p.2 - ((height - 5 + 1 : ℕ) : ZMod height)) := by
    simp only [torusEdgeShift, dite_eq_right he, p]
  rw [hshift, ← translateEdge_eq_map, torusVerticalReferenceEdge, translateEdge_torusUpEdge]
  conv_rhs => rw [(isVerticalTorusEdge_eq_upEdge hv).choose_spec]
  congr 1; apply Prod.ext <;> simp [p]

private noncomputable def torusHorizRefDatum
    {A : Tensor (torusGraph width height) d}
    (hAn : IsNormalTorusRectanglePEPS A) (hw : 7 ≤ width) (hh : 7 ≤ height) :=
  torusHorizontalRectangleBlockingDatum
    hAn.toNormalTorusRectangleInjectivityHypotheses hAn.unionClosure
    (xStart := width - 5) (yStart := height - 5)
    (by omega) (by omega) (Or.inl (by omega)) (Or.inl (by omega))

private noncomputable def torusVertRefDatum
    {A : Tensor (torusGraph width height) d}
    (hAn : IsNormalTorusRectanglePEPS A) (hw : 7 ≤ width) (hh : 7 ≤ height) :=
  torusVerticalRectangleBlockingDatum
    hAn.toNormalTorusRectangleInjectivityHypotheses hAn.unionClosure
    (xStart := width - 5) (yStart := height - 5)
    (by omega) (by omega) (Or.inl (by omega)) (Or.inl (by omega))

open scoped Classical in
/-- **Periodic every-edge blocking hypotheses on the `n × m` torus (`n, m ≥ 7`).**

Translating the seam-anchored reference blocking data to every edge of the discrete torus
gives an edge-centred partition `(A₁, A₂, A₃)` into injective regions around every edge.

Source: arXiv:1804.04964, Section 3, proof of Theorem 3, lines 1475--1500 of
`Papers/1804.04964/paper_normal.tex`. -/
noncomputable def normalTorusEdgeBlockingHypotheses
    {A : Tensor (torusGraph width height) d}
    (hA : IsTorusTranslationInvariant A) (hAn : IsNormalTorusRectanglePEPS A)
    (hw : 7 ≤ width) (hh : 7 ≤ height) :
    NormalEdgeBlockingHypotheses
      (regionInjectivityDataOf (G := torusGraph width height) A)
      (torusGraph width height) :=
  NormalEdgeBlockingHypotheses.ofBlockingData fun e =>
    let ab := torusEdgeShift e
    if he : IsHorizontalTorusEdge e then
      normalEdgeBlockingDataCast (hA ab.1 ab.2) (torusEdgeShift_map_horizontal he)
        (transportBlockingDataAlong A (translate ab.1 ab.2) (torusHorizRefDatum hAn hw hh))
    else
      normalEdgeBlockingDataCast (hA ab.1 ab.2) (torusEdgeShift_map_vertical he)
        (transportBlockingDataAlong A (translate ab.1 ab.2) (torusVertRefDatum hAn hw hh))

open scoped Classical in
/-- Two normal translation-invariant tensors share the same three-block partition at
every edge of the torus. -/
theorem normalTorusEdgeBlockingHypotheses_regions_eq
    {A B : Tensor (torusGraph width height) d}
    (hA : IsTorusTranslationInvariant A) (hB : IsTorusTranslationInvariant B)
    (hAn : IsNormalTorusRectanglePEPS A) (hBn : IsNormalTorusRectanglePEPS B)
    (hw : 7 ≤ width) (hh : 7 ≤ height) (e : Edge (torusGraph width height)) :
    (normalTorusEdgeBlockingHypotheses hA hAn hw hh).red e =
        (normalTorusEdgeBlockingHypotheses hB hBn hw hh).red e ∧
      (normalTorusEdgeBlockingHypotheses hA hAn hw hh).blue e =
        (normalTorusEdgeBlockingHypotheses hB hBn hw hh).blue e ∧
      (normalTorusEdgeBlockingHypotheses hA hAn hw hh).complement e =
        (normalTorusEdgeBlockingHypotheses hB hBn hw hh).complement e := by
  dsimp only [normalTorusEdgeBlockingHypotheses, NormalEdgeBlockingHypotheses.red,
    NormalEdgeBlockingHypotheses.blue, NormalEdgeBlockingHypotheses.complement,
    NormalEdgeBlockingHypotheses.ofBlockingData_blockingData]
  split_ifs <;>
    dsimp only [normalEdgeBlockingDataCast, transportBlockingDataAlong,
      torusHorizRefDatum, torusVertRefDatum] <;>
    split_ifs <;> exact ⟨rfl, rfl, rfl⟩

open scoped Classical in
/-- Every edge of the torus is the unique red-to-blue crossing of its periodic blocking
frame.

Source: arXiv:1804.04964, Section 3, proof of Theorem 3, lines 1475--1500 of
`Papers/1804.04964/paper_normal.tex`. -/
theorem normalTorusEdgeBlockingHypotheses_singleCrossing
    {A : Tensor (torusGraph width height) d}
    (hA : IsTorusTranslationInvariant A) (hAn : IsNormalTorusRectanglePEPS A)
    (hw : 7 ≤ width) (hh : 7 ≤ height) (e g : Edge (torusGraph width height)) :
    IsCrossingEdge (G := torusGraph width height) A
        ((normalTorusEdgeBlockingHypotheses hA hAn hw hh).red e)
        ((normalTorusEdgeBlockingHypotheses hA hAn hw hh).blue e) g ↔ g = e := by
  set ab := torusEdgeShift e
  dsimp only [normalTorusEdgeBlockingHypotheses, NormalEdgeBlockingHypotheses.red,
    NormalEdgeBlockingHypotheses.blue, NormalEdgeBlockingHypotheses.ofBlockingData_blockingData]
  by_cases he : IsHorizontalTorusEdge e
  · rw [dite_eq_left he]; dsimp only [normalEdgeBlockingDataCast]
    have htr := isCrossingEdge_transportBlockingDataAlong A (translate ab.1 ab.2)
      (torusHorizRefDatum hAn hw hh)
      (isCrossingEdge_torusHorizontalRectangleBlockingDatum A
        hAn.toNormalTorusRectangleInjectivityHypotheses hAn.unionClosure
        (xStart := width - 5) (yStart := height - 5)
        (by omega) (by omega) (Or.inl (by omega)) (Or.inl (by omega))) g
    exact (Iff.rfl.trans htr).trans (by rw [torusEdgeShift_map_horizontal he])
  · rw [dite_eq_right he]; dsimp only [normalEdgeBlockingDataCast]
    have htr := isCrossingEdge_transportBlockingDataAlong A (translate ab.1 ab.2)
      (torusVertRefDatum hAn hw hh)
      (isCrossingEdge_torusVerticalRectangleBlockingDatum A
        hAn.toNormalTorusRectangleInjectivityHypotheses hAn.unionClosure
        (xStart := width - 5) (yStart := height - 5)
        (by omega) (by omega) (Or.inl (by omega)) (Or.inl (by omega))) g
    exact (Iff.rfl.trans htr).trans (by rw [torusEdgeShift_map_vertical he])

private theorem coarseTensor_insertionIsomorphism {A B : Tensor (torusGraph width height) d}
    (FA : CoarseBlockingFrame A) (FB : CoarseBlockingFrame B)
    (hSame : SameState FA.coarseTensor FB.coarseTensor) :
    IsEdgeBlockedInsertionAlgebraIsomorphism (G := coarseGraph)
      FA.coarseTensor FB.coarseTensor coarseEdgeRB :=
  isEdgeBlockedInsertionAlgebraIsomorphism _ _ coarseEdgeRB
    FA.coarseTensor_edgeBlockedThreeSiteInjective FB.coarseTensor_edgeBlockedThreeSiteInjective
    hSame FA.pos_coarseBondDim FB.pos_coarseBondDim

open scoped Classical in
/-- **Normal edge blocking to a three-site injective chain and insertion isomorphism.**

For two translationally invariant normal PEPS tensors `A`, `B` on the periodic
`width × height` square lattice (`width, height ≥ 7`) with injective `2 × 3` and
`3 × 2` rectangles generating the same state, periodic translates of the seam-anchored
blocking frames yield at every edge `e` a shared injective partition `(A₁, A₂, A₃)`
whose coarse three-site chains are both injective (`EdgeBlockedThreeSiteInjective`),
generate the same coarse state, and satisfy the three-site insertion-algebra isomorphism
(`IsEdgeBlockedInsertionAlgebraIsomorphism`) on the distinguished coarse bond.

Source: arXiv:1804.04964, Section 3, proof of Theorem 3, lines 1475--1500 of
`Papers/1804.04964/paper_normal.tex`. -/
theorem normalTorusEdgeBlockingToInjectiveChain
    {A B : Tensor (torusGraph width height) d}
    (hA : IsTorusTranslationInvariant A) (hB : IsTorusTranslationInvariant B)
    (hAn : IsNormalTorusRectanglePEPS A) (hBn : IsNormalTorusRectanglePEPS B)
    (hw : 7 ≤ width) (hh : 7 ≤ height) (hAB : SameState A B)
    (e : Edge (torusGraph width height)) :
    let hd := physicalDim_pos_of_isNormalTorusRectanglePEPS hAn hw hh
    let HA := normalTorusEdgeBlockingHypotheses hA hAn hw hh
    let HB := normalTorusEdgeBlockingHypotheses hB hBn hw hh
    let FA := coherentFrameOfBlockingData (HA.blockingData e) hd hAn.bondDim_pos
    let FB := coherentFrameOfBlockingData (HB.blockingData e) hd hBn.bondDim_pos
    (HA.red e = HB.red e ∧ HA.blue e = HB.blue e ∧ HA.complement e = HB.complement e) ∧
      (∀ g, IsCrossingEdge (G := torusGraph width height) A
          (HA.red e) (HA.blue e) g ↔ g = e) ∧
      EdgeBlockedThreeSiteInjective (G := coarseGraph) FA.frame.coarseTensor coarseEdgeRB ∧
      EdgeBlockedThreeSiteInjective (G := coarseGraph) FB.frame.coarseTensor coarseEdgeRB ∧
      SameState FA.frame.coarseTensor FB.frame.coarseTensor ∧
      IsEdgeBlockedInsertionAlgebraIsomorphism (G := coarseGraph)
        FA.frame.coarseTensor FB.frame.coarseTensor coarseEdgeRB := by
  intro hd HA HB FA FB
  have hreg := normalTorusEdgeBlockingHypotheses_regions_eq hA hB hAn hBn hw hh e
  have hsingle := normalTorusEdgeBlockingHypotheses_singleCrossing hA hAn hw hh e
  have hbond : A.bondDim = B.bondDim :=
    bondDim_eq_of_normalTorusRectangle hA hB hAn hBn hw hh hAB hd
  have hInjA := FA.frame.coarseTensor_edgeBlockedThreeSiteInjective
  have hInjB := FB.frame.coarseTensor_edgeBlockedThreeSiteInjective
  have hSame := coarseTensor_sameState_of_sameState FA FB
    (coherentFrameOfBlockingData_isPartition (HA.blockingData e) hd hAn.bondDim_pos)
    (coherentFrameOfBlockingData_isPartition (HB.blockingData e) hd hBn.bondDim_pos)
    hreg.1 hreg.2.1 hreg.2.2 hbond hAB
  exact ⟨hreg, hsingle, hInjA, hInjB, hSame,
    coarseTensor_insertionIsomorphism FA.frame FB.frame hSame⟩

end PeriodicEdgeBlocking

/-! ### Single horizontal and vertical gauge matrices on the periodic square lattice -/

section SingleHVMatrices

variable {width height d : ℕ} [NeZero width] [NeZero height]
  [Fact (1 < width)] [Fact (1 < height)]

private theorem torusRightEdge_zero_fst :
    (torusRightEdge (0 : TorusVertex width height)).val.1 = 0 := by
  have hlt : (0 : TorusVertex width height) < ((0 : ZMod width) + 1, (0 : ZMod height)) := by
    change toLex ((0 : ZMod width).val, (0 : ZMod height).val) <
      toLex (((0 : ZMod width) + 1).val, (0 : ZMod height).val)
    rw [Prod.Lex.toLex_lt_toLex, zero_add, ZMod.val_zero, ZMod.val_one]
    exact Or.inl Nat.zero_lt_one
  rcases ManyBody.Edge.ofAdj_endpoints (torusGraph_adj_right (0 : ZMod width) (0 : ZMod height))
      with ⟨h1, _⟩ | ⟨h1, h2⟩
  · exact h1
  · exfalso
    have hedgelt := (torusRightEdge (0 : TorusVertex width height)).property.1
    change (torusRightEdge (0 : TorusVertex width height)).val.1 = _ at h1
    change (torusRightEdge (0 : TorusVertex width height)).val.2 = _ at h2
    rw [h1, h2] at hedgelt; exact lt_asymm hlt hedgelt

private theorem torusUpEdge_zero_fst :
    (torusUpEdge (0 : TorusVertex width height)).val.1 = 0 := by
  have hlt : (0 : TorusVertex width height) < ((0 : ZMod width), (0 : ZMod height) + 1) := by
    change toLex ((0 : ZMod width).val, (0 : ZMod height).val) <
      toLex ((0 : ZMod width).val, ((0 : ZMod height) + 1).val)
    rw [Prod.Lex.toLex_lt_toLex]
    exact Or.inr ⟨rfl, by simp [ZMod.val_zero, ZMod.val_one]⟩
  rcases ManyBody.Edge.ofAdj_endpoints (torusGraph_adj_up (0 : ZMod width) (0 : ZMod height))
      with ⟨h1, _⟩ | ⟨h1, h2⟩
  · exact h1
  · exfalso
    have hedgelt := (torusUpEdge (0 : TorusVertex width height)).property.1
    change (torusUpEdge (0 : TorusVertex width height)).val.1 = _ at h1
    change (torusUpEdge (0 : TorusVertex width height)).val.2 = _ at h2
    rw [h1, h2] at hedgelt; exact lt_asymm hlt hedgelt

open scoped Classical in
/-- The translation-covariant per-edge gauge family generated by one horizontal matrix `X`
and one vertical matrix `Y`. At every torus vertex `p` (interior or seam), `edgeGaugeAt`
acts by `Y` on north, `(X⁻¹)ᵀ` on east, `(Y⁻¹)ᵀ` on south, and `X` on west.

Source: arXiv:1804.04964, Section 3, Theorem 3, lines 1451--1471 of
`Papers/1804.04964/paper_normal.tex`. -/
noncomputable def torusEdgeGaugeOfHV
    (A : Tensor (torusGraph width height) d)
    (hU : TorusUniformBondDim A.bondDim
      (A.bondDim (torusRightEdge 0)) (A.bondDim (torusUpEdge 0)))
    (X : GL (Fin (A.bondDim (torusRightEdge 0))) ℂ)
    (Y : GL (Fin (A.bondDim (torusUpEdge 0))) ℂ) :
    (e : Edge (torusGraph width height)) → GL (Fin (A.bondDim e)) ℂ :=
  fun e =>
    if he : IsHorizontalTorusEdge e then
      if e.val.1.1 + 1 = e.val.2.1 then
        glReindex (hU.1 e he).symm ((glTranspose X)⁻¹)
      else
        glReindex (hU.1 e he).symm X
    else
      let hv := (torusEdge_horizontal_or_vertical e).resolve_left he
      if e.val.1.2 + 1 = e.val.2.2 then
        glReindex (hU.2 e hv).symm Y
      else
        glReindex (hU.2 e hv).symm ((glTranspose Y)⁻¹)

private theorem torusEdgeGaugeOfHV_rightEdge (A : Tensor (torusGraph width height) d)
    (hU : TorusUniformBondDim A.bondDim
      (A.bondDim (torusRightEdge 0)) (A.bondDim (torusUpEdge 0)))
    (hw : 2 < width) (X : GL (Fin (A.bondDim (torusRightEdge 0))) ℂ)
    (Y : GL (Fin (A.bondDim (torusUpEdge 0))) ℂ) (p : TorusVertex width height) :
    torusEdgeGaugeOfHV A hU X Y (torusRightEdge p) =
      if (torusRightEdge p).val.1 = p then
        glReindex (hU.1 (torusRightEdge p) (isHorizontalTorusEdge_torusRightEdge p)).symm
          ((glTranspose X)⁻¹)
      else
        glReindex (hU.1 (torusRightEdge p) (isHorizontalTorusEdge_torusRightEdge p)).symm X := by
  have he := isHorizontalTorusEdge_torusRightEdge p
  have hiff := torusRightEdge_fst_eq_iff hw p
  rw [torusEdgeGaugeOfHV, dite_eq_left he]
  by_cases hp : (torusRightEdge p).val.1 = p
  · rw [ite_eq_left hp, ite_eq_left (hiff.mp hp)]
  · rw [ite_eq_right hp, ite_eq_right (mt hiff.mpr hp)]

private theorem torusEdgeGaugeOfHV_upEdge (A : Tensor (torusGraph width height) d)
    (hU : TorusUniformBondDim A.bondDim
      (A.bondDim (torusRightEdge 0)) (A.bondDim (torusUpEdge 0)))
    (hh : 2 < height) (X : GL (Fin (A.bondDim (torusRightEdge 0))) ℂ)
    (Y : GL (Fin (A.bondDim (torusUpEdge 0))) ℂ) (p : TorusVertex width height) :
    torusEdgeGaugeOfHV A hU X Y (torusUpEdge p) =
      if (torusUpEdge p).val.1 = p then
        glReindex (hU.2 (torusUpEdge p) (isVerticalTorusEdge_torusUpEdge p)).symm Y
      else
        glReindex (hU.2 (torusUpEdge p) (isVerticalTorusEdge_torusUpEdge p)).symm
          ((glTranspose Y)⁻¹) := by
  have hv := isVerticalTorusEdge_torusUpEdge p
  have hnh : ¬ IsHorizontalTorusEdge (torusUpEdge p) :=
    fun hc => torusEdge_not_horizontal_and_vertical _ ⟨hc, hv⟩
  have hiff := torusUpEdge_fst_eq_iff hh p
  rw [torusEdgeGaugeOfHV, dite_eq_right hnh]
  by_cases hp : (torusUpEdge p).val.1 = p
  · rw [ite_eq_left hp, ite_eq_left (hiff.mp hp)]
  · rw [ite_eq_right hp, ite_eq_right (mt hiff.mpr hp)]

/-- Evaluating `torusEdgeGaugeOfHV` at the origin right edge recovers `(Xᵀ)⁻¹`. -/
theorem torusEdgeGaugeOfHV_rightEdge_zero (A : Tensor (torusGraph width height) d)
    (hU : TorusUniformBondDim A.bondDim
      (A.bondDim (torusRightEdge 0)) (A.bondDim (torusUpEdge 0)))
    (hw : 2 < width) (X : GL (Fin (A.bondDim (torusRightEdge 0))) ℂ)
    (Y : GL (Fin (A.bondDim (torusUpEdge 0))) ℂ) :
    torusEdgeGaugeOfHV A hU X Y (torusRightEdge 0) = (glTranspose X)⁻¹ := by
  rw [torusEdgeGaugeOfHV_rightEdge A hU hw X Y 0, ite_eq_left torusRightEdge_zero_fst,
    glReindex_self]

/-- Evaluating `torusEdgeGaugeOfHV` at the origin up edge recovers `Y`. -/
theorem torusEdgeGaugeOfHV_upEdge_zero (A : Tensor (torusGraph width height) d)
    (hU : TorusUniformBondDim A.bondDim
      (A.bondDim (torusRightEdge 0)) (A.bondDim (torusUpEdge 0)))
    (hh : 2 < height) (X : GL (Fin (A.bondDim (torusRightEdge 0))) ℂ)
    (Y : GL (Fin (A.bondDim (torusUpEdge 0))) ℂ) :
    torusEdgeGaugeOfHV A hU X Y (torusUpEdge 0) = Y := by
  rw [torusEdgeGaugeOfHV_upEdge A hU hh X Y 0, ite_eq_left torusUpEdge_zero_fst, glReindex_self]

/-- Inverting `X` and `Y` inverts `torusEdgeGaugeOfHV` pointwise on every edge. -/
theorem torusEdgeGaugeOfHV_inv (A : Tensor (torusGraph width height) d)
    (hU : TorusUniformBondDim A.bondDim
      (A.bondDim (torusRightEdge 0)) (A.bondDim (torusUpEdge 0)))
    (X : GL (Fin (A.bondDim (torusRightEdge 0))) ℂ)
    (Y : GL (Fin (A.bondDim (torusUpEdge 0))) ℂ) (e : Edge (torusGraph width height)) :
    torusEdgeGaugeOfHV A hU X⁻¹ Y⁻¹ e = (torusEdgeGaugeOfHV A hU X Y e)⁻¹ := by
  unfold torusEdgeGaugeOfHV
  split_ifs with he hord hord
  · rw [← map_inv, glTranspose_inv, inv_inv, inv_inv]
  · rw [← map_inv]
  · rw [← map_inv]
  · rw [← map_inv, glTranspose_inv, inv_inv, inv_inv]

/-- `torusEdgeGaugeOfHV` acts as `Y` on the north leg of every vertex, interior or seam. -/
theorem edgeGaugeAt_torusEdgeGaugeOfHV_top (A : Tensor (torusGraph width height) d)
    (hU : TorusUniformBondDim A.bondDim
      (A.bondDim (torusRightEdge 0)) (A.bondDim (torusUpEdge 0)))
    (hh : 2 < height) (X : GL (Fin (A.bondDim (torusRightEdge 0))) ℂ)
    (Y : GL (Fin (A.bondDim (torusUpEdge 0))) ℂ) (p : TorusVertex width height) :
    edgeGaugeAt A (torusEdgeGaugeOfHV A hU X Y) p (torusTopLeg p) =
      (glReindex (hU.2 (torusUpEdge p) (isVerticalTorusEdge_torusUpEdge p)).symm Y).val := by
  change (if (torusUpEdge p).val.1 = p then (torusEdgeGaugeOfHV A hU X Y (torusUpEdge p)).val
    else ((torusEdgeGaugeOfHV A hU X Y (torusUpEdge p))⁻¹).valᵀ) = _
  rw [torusEdgeGaugeOfHV_upEdge A hU hh X Y p]
  by_cases hp : (torusUpEdge p).val.1 = p
  · rw [ite_eq_left hp, ite_eq_left hp]
  · rw [ite_eq_right hp, ite_eq_right hp, ← map_inv, inv_inv,
      ← glTranspose_coe, glTranspose_glReindex, glTranspose_glTranspose]

/-- `torusEdgeGaugeOfHV` acts as `(X⁻¹)ᵀ` on the east leg of every vertex. -/
theorem edgeGaugeAt_torusEdgeGaugeOfHV_right (A : Tensor (torusGraph width height) d)
    (hU : TorusUniformBondDim A.bondDim
      (A.bondDim (torusRightEdge 0)) (A.bondDim (torusUpEdge 0)))
    (hw : 2 < width) (X : GL (Fin (A.bondDim (torusRightEdge 0))) ℂ)
    (Y : GL (Fin (A.bondDim (torusUpEdge 0))) ℂ) (p : TorusVertex width height) :
    edgeGaugeAt A (torusEdgeGaugeOfHV A hU X Y) p (torusRightLeg p) =
      (glReindex (hU.1 (torusRightEdge p) (isHorizontalTorusEdge_torusRightEdge p)).symm
          ((glTranspose X)⁻¹)).val := by
  change (if (torusRightEdge p).val.1 = p then (torusEdgeGaugeOfHV A hU X Y (torusRightEdge p)).val
    else ((torusEdgeGaugeOfHV A hU X Y (torusRightEdge p))⁻¹).valᵀ) = _
  rw [torusEdgeGaugeOfHV_rightEdge A hU hw X Y p]
  by_cases hp : (torusRightEdge p).val.1 = p
  · rw [ite_eq_left hp, ite_eq_left hp]
  · rw [ite_eq_right hp, ite_eq_right hp, ← map_inv,
      ← glTranspose_coe, glTranspose_glReindex, glTranspose_inv]

/-- `torusEdgeGaugeOfHV` acts as `(Y⁻¹)ᵀ` on the south leg of every vertex. -/
theorem edgeGaugeAt_torusEdgeGaugeOfHV_down (A : Tensor (torusGraph width height) d)
    (hU : TorusUniformBondDim A.bondDim
      (A.bondDim (torusRightEdge 0)) (A.bondDim (torusUpEdge 0)))
    (hh : 2 < height) (X : GL (Fin (A.bondDim (torusRightEdge 0))) ℂ)
    (Y : GL (Fin (A.bondDim (torusUpEdge 0))) ℂ) (p : TorusVertex width height) :
    edgeGaugeAt A (torusEdgeGaugeOfHV A hU X Y) p (torusDownLeg p) =
      (glReindex (hU.2 (torusDownEdge p) (isVerticalTorusEdge_torusUpEdge (p.1, p.2 - 1))).symm
          ((glTranspose Y)⁻¹)).val := by
  set q : TorusVertex width height := (p.1, p.2 - 1) with hq
  have hqp : q ≠ p := fun hc =>
    one_ne_zero (α := ZMod height) (sub_eq_self.mp (congrArg Prod.snd hc))
  have hinc : (torusUpEdge q).val.1 = p ↔ (torusUpEdge q).val.1 ≠ q := by
    rcases ManyBody.Edge.ofAdj_endpoints (torusGraph_adj_up q.1 q.2) with ⟨h1, _⟩ | ⟨h1, _⟩
    · change (torusUpEdge q).val.1 = q at h1; rw [h1]; exact iff_of_false hqp (by simp)
    · change (torusUpEdge q).val.1 = (q.1, q.2 + 1) at h1
      have h1' : (torusUpEdge q).val.1 = p := by simpa [hq] using h1
      rw [h1']; exact iff_of_true rfl hqp.symm
  change (if (torusUpEdge q).val.1 = p then (torusEdgeGaugeOfHV A hU X Y (torusUpEdge q)).val
    else ((torusEdgeGaugeOfHV A hU X Y (torusUpEdge q))⁻¹).valᵀ) = _
  rw [torusEdgeGaugeOfHV_upEdge A hU hh X Y q]
  by_cases hp : (torusUpEdge q).val.1 = p
  · rw [ite_eq_left hp, ite_eq_right (hinc.mp hp)]; rfl
  · rw [ite_eq_right hp, ite_eq_left (not_not.mp (mt hinc.mpr hp)), ← map_inv,
      ← glTranspose_coe, glTranspose_glReindex, glTranspose_inv]; rfl

/-- `torusEdgeGaugeOfHV` acts as `X` on the west leg of every vertex. -/
theorem edgeGaugeAt_torusEdgeGaugeOfHV_left (A : Tensor (torusGraph width height) d)
    (hU : TorusUniformBondDim A.bondDim
      (A.bondDim (torusRightEdge 0)) (A.bondDim (torusUpEdge 0)))
    (hw : 2 < width) (X : GL (Fin (A.bondDim (torusRightEdge 0))) ℂ)
    (Y : GL (Fin (A.bondDim (torusUpEdge 0))) ℂ) (p : TorusVertex width height) :
    edgeGaugeAt A (torusEdgeGaugeOfHV A hU X Y) p (torusLeftLeg p) =
      (glReindex
          (hU.1 (torusLeftEdge p)
            (isHorizontalTorusEdge_torusRightEdge (p.1 - 1, p.2))).symm X).val := by
  set q : TorusVertex width height := (p.1 - 1, p.2) with hq
  have hqp : q ≠ p := fun hc =>
    one_ne_zero (α := ZMod width) (sub_eq_self.mp (congrArg Prod.fst hc))
  have hinc : (torusRightEdge q).val.1 = p ↔ (torusRightEdge q).val.1 ≠ q := by
    rcases ManyBody.Edge.ofAdj_endpoints (torusGraph_adj_right q.1 q.2)
        with ⟨h1, _⟩ | ⟨h1, _⟩
    · change (torusRightEdge q).val.1 = q at h1; rw [h1]; exact iff_of_false hqp (by simp)
    · change (torusRightEdge q).val.1 = (q.1 + 1, q.2) at h1
      have h1' : (torusRightEdge q).val.1 = p := by simpa [hq] using h1
      rw [h1']; exact iff_of_true rfl hqp.symm
  change (if (torusRightEdge q).val.1 = p then (torusEdgeGaugeOfHV A hU X Y (torusRightEdge q)).val
    else ((torusEdgeGaugeOfHV A hU X Y (torusRightEdge q))⁻¹).valᵀ) = _
  rw [torusEdgeGaugeOfHV_rightEdge A hU hw X Y q]
  by_cases hp : (torusRightEdge q).val.1 = p
  · rw [ite_eq_left hp, ite_eq_right (hinc.mp hp)]; rfl
  · rw [ite_eq_right hp, ite_eq_left (not_not.mp (mt hinc.mpr hp)), ← map_inv,
      inv_inv, ← glTranspose_coe, glTranspose_glReindex, glTranspose_glTranspose]; rfl

/-- Every translation-covariant gauge family on a torus with `width, height > 2` equals
`torusEdgeGaugeOfHV` for a single horizontal matrix `X` and a single vertical matrix `Y`.

Source: arXiv:1804.04964, Section 3, proof of Theorem 3, line 1498 of
`Papers/1804.04964/paper_normal.tex`. -/
theorem eq_torusEdgeGaugeOfHV_of_isTranslationCovariant
    {A : Tensor (torusGraph width height) d}
    (hA : IsTorusTranslationInvariant A) (hw : 2 < width) (hh : 2 < height)
    {Z : (e : Edge (torusGraph width height)) → GL (Fin (A.bondDim e)) ℂ}
    (hZcov : IsTranslationCovariantGaugeFamily A Z) :
    Z = torusEdgeGaugeOfHV A (torusUniformBondDim_of_translationInvariant hA)
      ((glTranspose (Z (torusRightEdge 0)))⁻¹) (Z (torusUpEdge 0)) := by
  let hU := torusUniformBondDim_of_translationInvariant hA
  funext e
  rcases torusEdge_horizontal_or_vertical e with he | hv
  · obtain ⟨p, rfl⟩ := isHorizontalTorusEdge_eq_rightEdge he
    have hmap : ManyBody.Edge.map (translate p.1 p.2) (torusRightEdge 0) = torusRightEdge p := by
      rw [← translateEdge_eq_map, translateEdge_torusRightEdge]
      congr 1; apply Prod.ext <;> simp
    have h0 : translate p.1 p.2 (torusRightEdge (0 : TorusVertex width height)).val.1 = p := by
      rw [torusRightEdge_zero_fst]; apply Prod.ext <;> simp
    rw [torusEdgeGaugeOfHV_rightEdge A hU hw _ _ p, glTranspose_inv, inv_inv,
      glTranspose_glTranspose]
    have hbd : A.bondDim (torusRightEdge 0) =
        A.bondDim (ManyBody.Edge.map (translate p.1 p.2) (torusRightEdge 0)) := by
      rw [hmap]; exact (hU.1 (torusRightEdge p) he).symm
    have hcov := hZcov p.1 p.2 (torusRightEdge 0) hbd
    rw [h0] at hcov; revert hcov hbd; rw [hmap]; intro _ hcov; exact hcov
  · obtain ⟨p, rfl⟩ := isVerticalTorusEdge_eq_upEdge hv
    have hmap : ManyBody.Edge.map (translate p.1 p.2) (torusUpEdge 0) = torusUpEdge p := by
      rw [← translateEdge_eq_map, translateEdge_torusUpEdge]
      congr 1; apply Prod.ext <;> simp
    have h0 : translate p.1 p.2 (torusUpEdge (0 : TorusVertex width height)).val.1 = p := by
      rw [torusUpEdge_zero_fst]; apply Prod.ext <;> simp
    rw [torusEdgeGaugeOfHV_upEdge A hU hh _ _ p]
    have hbd : A.bondDim (torusUpEdge 0) =
        A.bondDim (ManyBody.Edge.map (translate p.1 p.2) (torusUpEdge 0)) := by
      rw [hmap]; exact (hU.2 (torusUpEdge p) hv).symm
    have hcov := hZcov p.1 p.2 (torusUpEdge 0) hbd
    rw [h0] at hcov; revert hcov hbd; rw [hmap]; intro _ hcov; exact hcov

private theorem gaugeVertex_applyGauge_inv {V : Type*} [Fintype V] [LinearOrder V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (B : Tensor G d) (Z : (e : Edge G) → GL (Fin (B.bondDim e)) ℂ)
    (v : V) (η : LocalVirtualConfig B v) (σ : Fin d) :
    gaugeVertex (applyGauge B Z) (fun e => (Z e)⁻¹) v η σ = B.component v η σ := by
  classical
  have hmul : ∀ ie : IncidentEdge G v,
      edgeGaugeAt B (fun e => (Z e)⁻¹) v ie * edgeGaugeAt B Z v ie = 1 := by
    intro ie; unfold edgeGaugeAt
    by_cases h : ie.val.val.1 = v
    · rw [ite_eq_left h, ite_eq_left h, ← Units.val_mul, inv_mul_cancel, Units.val_one]
    · rw [ite_eq_right h, ite_eq_right h, inv_inv, ← Matrix.transpose_mul,
        ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.transpose_one]
  have h1 : gaugeVertex (applyGauge B Z) (fun e => (Z e)⁻¹) v η σ =
      ∑ η' : LocalVirtualConfig B v,
        (∏ ie : IncidentEdge G v, edgeGaugeAt B (fun e => (Z e)⁻¹) v ie (η ie) (η' ie)) *
          ∑ η'' : LocalVirtualConfig B v,
            (∏ ie : IncidentEdge G v, edgeGaugeAt B Z v ie (η' ie) (η'' ie)) *
              B.component v η'' σ := by
    unfold gaugeVertex applyGauge gaugeVertex
    rfl
  rw [h1]
  calc _ = ∑ η'' : LocalVirtualConfig B v,
          (∑ η' : LocalVirtualConfig B v, ∏ ie : IncidentEdge G v,
            edgeGaugeAt B (fun e => (Z e)⁻¹) v ie (η ie) (η' ie) *
              edgeGaugeAt B Z v ie (η' ie) (η'' ie)) * B.component v η'' σ := by
        simp_rw [Finset.mul_sum, ← mul_assoc, ← Finset.prod_mul_distrib]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun η'' _ => (Finset.sum_mul _ _ _).symm
    _ = ∑ η'' : LocalVirtualConfig B v,
          (∏ ie : IncidentEdge G v,
            (edgeGaugeAt B (fun e => (Z e)⁻¹) v ie * edgeGaugeAt B Z v ie) (η ie) (η'' ie)) *
            B.component v η'' σ := by
        refine Finset.sum_congr rfl fun η'' _ => congrArg (· * _) ?_
        simp only [Matrix.mul_apply, Finset.prod_univ_sum, Fintype.piFinset_univ]
    _ = ∑ η'' : LocalVirtualConfig B v,
          (if η = η'' then (1 : ℂ) else 0) * B.component v η'' σ := by
        refine Finset.sum_congr rfl fun η'' _ => congrArg (· * _) ?_
        by_cases heq : η = η''
        · subst heq; rw [ite_eq_left rfl]
          exact Finset.prod_eq_one fun ie _ => by rw [hmul ie, Matrix.one_apply_eq]
        · rw [ite_eq_right heq]
          have ⟨ie, hie⟩ : ∃ ie, η ie ≠ η'' ie := by
            by_contra hall; push Not at hall; exact heq (funext hall)
          exact Finset.prod_eq_zero (Finset.mem_univ ie) (by rw [hmul ie, Matrix.one_apply_ne hie])
    _ = B.component v η σ := by
        rw [Finset.sum_eq_single η]
        · simp
        · intro _ _ hne; rw [ite_eq_right hne.symm, zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h

private theorem perVertex_gauge_invert
    {A B : Tensor (torusGraph width height) d} (hbond : A.bondDim = B.bondDim)
    (Z : (e : Edge (torusGraph width height)) → GL (Fin (B.bondDim e)) ℂ)
    {μ : ℂ} (hμ : μ ^ (width * height) = 1)
    (hPV : ∀ (v : TorusVertex width height) (η : LocalVirtualConfig A v) (σ : Fin d),
      A.component v η σ =
        μ * gaugeVertex B Z v (fun ie => Fin.cast (congr_fun hbond ie.val) (η ie)) σ)
    (v : TorusVertex width height) (η : LocalVirtualConfig A v) (σ : Fin d) :
    B.component v (fun ie => Fin.cast (congr_fun hbond ie.val) (η ie)) σ =
      μ⁻¹ * gaugeVertex A (fun e => glReindex (congr_fun hbond e).symm (Z e)⁻¹) v η σ := by
  classical
  have hμne : μ ≠ 0 := fun h0 => by
    have hpos : 0 < width * height := Nat.mul_pos (NeZero.pos width) (NeZero.pos height)
    rw [h0, zero_pow hpos.ne'] at hμ; exact zero_ne_one hμ
  let eCast : LocalVirtualConfig A v ≃ LocalVirtualConfig B v :=
    Equiv.piCongrRight fun ie => finCongr (congr_fun hbond ie.val)
  have hga : gaugeVertex A (fun e => glReindex (congr_fun hbond e).symm (Z e)⁻¹) v η σ =
      μ * gaugeVertex (applyGauge B Z) (fun e => (Z e)⁻¹) v (eCast η) σ := by
    unfold gaugeVertex
    simp_rw [hPV v _ σ]
    have hsum :
        ∑ η' : LocalVirtualConfig A v,
          (∏ ie : IncidentEdge (torusGraph width height) v,
            edgeGaugeAt (applyGauge B Z) (fun e => (Z e)⁻¹) v ie (eCast η ie) (eCast η' ie)) *
            (applyGauge B Z).component v (eCast η') σ =
        ∑ ξ : LocalVirtualConfig (applyGauge B Z) v,
          (∏ ie : IncidentEdge (torusGraph width height) v,
            edgeGaugeAt (applyGauge B Z) (fun e => (Z e)⁻¹) v ie (eCast η ie) (ξ ie)) *
            (applyGauge B Z).component v ξ σ :=
      Fintype.sum_equiv eCast _ _ fun _ => rfl
    refine Eq.trans ?_ (congrArg (μ * ·) hsum)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun η' _ => ?_
    have hprod : (∏ ie : IncidentEdge (torusGraph width height) v,
        edgeGaugeAt A (fun e => glReindex (congr_fun hbond e).symm (Z e)⁻¹)
          v ie (η ie) (η' ie)) =
        ∏ ie : IncidentEdge (torusGraph width height) v,
          edgeGaugeAt (applyGauge B Z) (fun e => (Z e)⁻¹) v ie (eCast η ie) (eCast η' ie) := by
      refine Finset.prod_congr rfl fun ie _ => ?_
      unfold edgeGaugeAt
      by_cases h : ie.val.val.1 = v
      · rw [ite_eq_left h, ite_eq_left h]; rfl
      · rw [ite_eq_right h, ite_eq_right h, ← map_inv, glReindex_coe]; rfl
    rw [hprod]; exact mul_left_comm _ _ _
  rw [hga, gaugeVertex_applyGauge_inv, ← mul_assoc, inv_mul_cancel₀ hμne, one_mul]; rfl

/-- **Translationally invariant normal gauge absorption.**

In the translationally invariant normal periodic square-lattice setting of
arXiv:1804.04964, Theorem 3 (`width, height ≥ 7`), the edge gauges from the periodic
edge blocking are represented by one horizontal matrix `X` and one vertical matrix `Y`.
Absorbing `Z = torusEdgeGaugeOfHV B hUB X⁻¹ Y⁻¹` into `B` yields
`Btilde = absorbEdgeGauges B Z` satisfying `PostAbsorptionEdgeInsertionEquality A Btilde`,
and `B` satisfies the local gauge relation
`B = λ · (Y on north)(Y⁻¹ on south)(X on west)(X⁻¹ on east) A` with `λ^{n·m} = 1`.

Source: arXiv:1804.04964, Section 3, proof of Theorem 3, lines 1498--1571 of
`Papers/1804.04964/paper_normal.tex`. -/
theorem tiNormalGaugeAbsorption
    {A B : Tensor (torusGraph width height) d}
    (hA : IsTorusTranslationInvariant A) (hB : IsTorusTranslationInvariant B)
    (hAn : IsNormalTorusRectanglePEPS A) (hBn : IsNormalTorusRectanglePEPS B)
    (hw : 7 ≤ width) (hh : 7 ≤ height) (hAB : SameState A B) :
    let hUA := torusUniformBondDim_of_translationInvariant hA
    let hUB := torusUniformBondDim_of_translationInvariant hB
    ∃ (hbond : A.bondDim = B.bondDim)
      (X : GL (Fin (B.bondDim (torusRightEdge 0))) ℂ)
      (Y : GL (Fin (B.bondDim (torusUpEdge 0))) ℂ)
      (lam : ℂ),
      PostAbsorptionEdgeInsertionEquality A
        (absorbEdgeGauges B (torusEdgeGaugeOfHV B hUB X⁻¹ Y⁻¹)) ∧
      lam ^ (width * height) = 1 ∧
      ∀ (v : TorusVertex width height) (η : LocalVirtualConfig A v) (σ : Fin d),
        B.component v (fun ie => Fin.cast (congr_fun hbond ie.val) (η ie)) σ =
          lam * gaugeVertex A
            (torusEdgeGaugeOfHV A hUA
              (glReindex (congr_fun hbond (torusRightEdge 0)).symm X)
              (glReindex (congr_fun hbond (torusUpEdge 0)).symm Y)) v η σ := by
  intro hUA hUB
  have hd : 0 < d := physicalDim_pos_of_isNormalTorusRectanglePEPS hAn hw hh
  obtain ⟨hbond, Z, hZcov, hedge, μ, hPV, hμ⟩ :=
    fundamentalTheorem_normalTorusPEPS_unconditional hA hB hAn hBn hw hh hAB hd
  let X : GL (Fin (B.bondDim (torusRightEdge 0))) ℂ := glTranspose (Z (torusRightEdge 0))
  let Y : GL (Fin (B.bondDim (torusUpEdge 0))) ℂ := (Z (torusUpEdge 0))⁻¹
  have hZeq : Z = torusEdgeGaugeOfHV B hUB X⁻¹ Y⁻¹ := by
    have hcov := eq_torusEdgeGaugeOfHV_of_isTranslationCovariant hB (by omega) (by omega) hZcov
    have hY : Z (torusUpEdge 0) = Y⁻¹ := (inv_inv _).symm
    rwa [hY] at hcov
  have hZinv : (fun e => glReindex (congr_fun hbond e).symm (Z e)⁻¹) =
      torusEdgeGaugeOfHV A hUA
        (glReindex (congr_fun hbond (torusRightEdge 0)).symm X)
        (glReindex (congr_fun hbond (torusUpEdge 0)).symm Y) := by
    funext e
    rw [hZeq, ← torusEdgeGaugeOfHV_inv, inv_inv, inv_inv]
    unfold torusEdgeGaugeOfHV
    split_ifs with he hord hord
    · rw [glTranspose_glReindex, ← map_inv, glReindex_glReindex, glReindex_glReindex]
    · rw [glReindex_glReindex, glReindex_glReindex]
    · rw [glReindex_glReindex, glReindex_glReindex]
    · rw [glTranspose_glReindex, ← map_inv, glReindex_glReindex, glReindex_glReindex]
  refine ⟨hbond, X, Y, μ⁻¹, ⟨hbond, fun e σ N => ?_⟩, ?_, fun v η σ => ?_⟩
  · change edgeInsertedCoeff A e σ N =
      edgeInsertedCoeff (applyGauge B (torusEdgeGaugeOfHV B hUB X⁻¹ Y⁻¹)) e σ _
    rw [← hZeq]; exact hedge e σ N
  · rw [inv_pow, hμ, inv_one]
  · have hinv := perVertex_gauge_invert hbond Z hμ hPV v η σ
    rwa [hZinv] at hinv

/-- **Uniqueness of the horizontal and vertical gauges from gauge absorption.**

Any two pairs `(X, Y)` and `(X', Y')` whose absorbed tensors satisfy
`PostAbsorptionEdgeInsertionEquality` against `A` differ by multiplicative scalars.

Source: arXiv:1804.04964, Section 3, Theorem 3, line 1471 of
`Papers/1804.04964/paper_normal.tex`. -/
theorem tiNormalGaugeAbsorption_unique
    {A B : Tensor (torusGraph width height) d}
    (hA : IsTorusTranslationInvariant A) (hB : IsTorusTranslationInvariant B)
    (hAn : IsNormalTorusRectanglePEPS A) (hBn : IsNormalTorusRectanglePEPS B)
    (hw : 7 ≤ width) (hh : 7 ≤ height) (hAB : SameState A B)
    (X X' : GL (Fin (B.bondDim (torusRightEdge 0))) ℂ)
    (Y Y' : GL (Fin (B.bondDim (torusUpEdge 0))) ℂ)
    (hPost : PostAbsorptionEdgeInsertionEquality A
      (absorbEdgeGauges B
        (torusEdgeGaugeOfHV B (torusUniformBondDim_of_translationInvariant hB) X⁻¹ Y⁻¹)))
    (hPost' : PostAbsorptionEdgeInsertionEquality A
      (absorbEdgeGauges B
        (torusEdgeGaugeOfHV B (torusUniformBondDim_of_translationInvariant hB) X'⁻¹ Y'⁻¹))) :
    ∃ cx cy : ℂˣ,
      X'.val = (cx : ℂ) • X.val ∧ Y'.val = (cy : ℂ) • Y.val := by
  have hd : 0 < d := physicalDim_pos_of_isNormalTorusRectanglePEPS hAn hw hh
  have hbond : A.bondDim = B.bondDim := hPost.bondDim_eq
  let hUB := torusUniformBondDim_of_translationInvariant hB
  obtain ⟨cx, hcx⟩ := torusAbsorbedGauge_unique_scalar hA hB hAn hBn hw hh hbond hAB hd
    (torusEdgeGaugeOfHV B hUB X⁻¹ Y⁻¹) (torusEdgeGaugeOfHV B hUB X'⁻¹ Y'⁻¹)
    (torusRightEdge 0) (hPost.edgeInsertedCoeff_eq (torusRightEdge 0))
    (hPost'.edgeInsertedCoeff_eq (torusRightEdge 0))
  obtain ⟨cy, hcy⟩ := torusAbsorbedGauge_unique_scalar hA hB hAn hBn hw hh hbond hAB hd
    (torusEdgeGaugeOfHV B hUB X⁻¹ Y⁻¹) (torusEdgeGaugeOfHV B hUB X'⁻¹ Y'⁻¹)
    (torusUpEdge 0) (hPost.edgeInsertedCoeff_eq (torusUpEdge 0))
    (hPost'.edgeInsertedCoeff_eq (torusUpEdge 0))
  rw [torusEdgeGaugeOfHV_rightEdge_zero B hUB (by omega),
    torusEdgeGaugeOfHV_rightEdge_zero B hUB (by omega),
    glTranspose_inv, inv_inv, glTranspose_inv, inv_inv, glTranspose_coe, glTranspose_coe] at hcx
  rw [torusEdgeGaugeOfHV_upEdge_zero B hUB (by omega),
    torusEdgeGaugeOfHV_upEdge_zero B hUB (by omega)] at hcy
  have hXeq : X'.val = (cx : ℂ) • X.val := by
    have htr := congrArg Matrix.transpose hcx
    rwa [Matrix.transpose_transpose, Matrix.transpose_smul, Matrix.transpose_transpose] at htr
  have hYeq : Y'.val = ((cy⁻¹ : ℂˣ) : ℂ) • Y.val := by
    have hinv := gl_inv_coe_smul (W := Y⁻¹) (W' := Y'⁻¹) hcy
    rwa [inv_inv, inv_inv] at hinv
  exact ⟨cx, cy⁻¹, hXeq, hYeq⟩

/-- **Fundamental Theorem for normal square-lattice PEPS (Molnár et al., Theorem 3).**

Let `A` and `B` be translationally invariant normal PEPS tensors on the periodic
`width × height` square lattice (`width, height ≥ 7`) whose `2 × 3` and `3 × 2`
rectangles are injective. If `A` and `B` generate the same state, then their bond
dimensions coincide and there exist a horizontal gauge `X`, a vertical gauge `Y`, and a
scalar `λ` with `λ^{width·height} = 1` such that `B` is obtained from `A` by acting with
`λ` and `(Y on north)(Y⁻¹ on south)(X on west)(X⁻¹ on east)` at every site.

Source: arXiv:1804.04964, Section 3, Theorem 3, lines 1451--1472 of
`Papers/1804.04964/paper_normal.tex`. -/
theorem fundamentalTheorem_normalSquarePEPS
    {A B : Tensor (torusGraph width height) d}
    (hA : IsTorusTranslationInvariant A) (hB : IsTorusTranslationInvariant B)
    (hAn : IsNormalTorusRectanglePEPS A) (hBn : IsNormalTorusRectanglePEPS B)
    (hw : 7 ≤ width) (hh : 7 ≤ height) (hAB : SameState A B) :
    let hUA := torusUniformBondDim_of_translationInvariant hA
    ∃ (hbond : A.bondDim = B.bondDim)
      (X : GL (Fin (A.bondDim (torusRightEdge 0))) ℂ)
      (Y : GL (Fin (A.bondDim (torusUpEdge 0))) ℂ)
      (lam : ℂ),
      lam ^ (width * height) = 1 ∧
      ∀ (v : TorusVertex width height) (η : LocalVirtualConfig A v) (σ : Fin d),
        B.component v (fun ie => Fin.cast (congr_fun hbond ie.val) (η ie)) σ =
          lam * gaugeVertex A (torusEdgeGaugeOfHV A hUA X Y) v η σ := by
  intro hUA
  obtain ⟨hbond, XB, YB, lam, _, hlam, hrel⟩ :=
    tiNormalGaugeAbsorption hA hB hAn hBn hw hh hAB
  exact ⟨hbond, glReindex (congr_fun hbond (torusRightEdge 0)).symm XB,
    glReindex (congr_fun hbond (torusUpEdge 0)).symm YB, lam, hlam, hrel⟩

/-- **Uniqueness clause of Theorem 3.**

Two pairs `(X, Y)` and `(X', Y')` realizing the Theorem 3 local gauge relation with
`λ^{width·height} = λ'^{width·height} = 1` differ by multiplicative constants.

Source: arXiv:1804.04964, Section 3, Theorem 3, line 1471 of
`Papers/1804.04964/paper_normal.tex`. -/
theorem fundamentalTheorem_normalSquarePEPS_unique
    {A B : Tensor (torusGraph width height) d}
    (hA : IsTorusTranslationInvariant A) (hB : IsTorusTranslationInvariant B)
    (hAn : IsNormalTorusRectanglePEPS A) (hBn : IsNormalTorusRectanglePEPS B)
    (hw : 7 ≤ width) (hh : 7 ≤ height) (hbond : A.bondDim = B.bondDim)
    (hAB : SameState A B)
    (X X' : GL (Fin (A.bondDim (torusRightEdge 0))) ℂ)
    (Y Y' : GL (Fin (A.bondDim (torusUpEdge 0))) ℂ)
    {lam lam' : ℂ} (hlam : lam ^ (width * height) = 1) (hlam' : lam' ^ (width * height) = 1)
    (hPV : ∀ (v : TorusVertex width height) (η : LocalVirtualConfig A v) (σ : Fin d),
      B.component v (fun ie => Fin.cast (congr_fun hbond ie.val) (η ie)) σ =
        lam * gaugeVertex A
          (torusEdgeGaugeOfHV A (torusUniformBondDim_of_translationInvariant hA) X Y) v η σ)
    (hPV' : ∀ (v : TorusVertex width height) (η : LocalVirtualConfig A v) (σ : Fin d),
      B.component v (fun ie => Fin.cast (congr_fun hbond ie.val) (η ie)) σ =
        lam' * gaugeVertex A
          (torusEdgeGaugeOfHV A (torusUniformBondDim_of_translationInvariant hA) X' Y') v η σ) :
    ∃ cx cy : ℂˣ,
      X'.val = (cx : ℂ) • X.val ∧ Y'.val = (cy : ℂ) • Y.val := by
  have hd : 0 < d := physicalDim_pos_of_isNormalTorusRectanglePEPS hAn hw hh
  let hUA := torusUniformBondDim_of_translationInvariant hA
  have hcast : ∀ (v : TorusVertex width height) (ζ : LocalVirtualConfig B v),
      (fun ie : IncidentEdge (torusGraph width height) v =>
        Fin.cast (congr_fun hbond ie.val) (Fin.cast (congr_fun hbond.symm ie.val) (ζ ie))) = ζ :=
    fun _ _ => funext fun _ => Fin.ext (by simp)
  have hPV_B : ∀ (v : TorusVertex width height) (ζ : LocalVirtualConfig B v) (σ : Fin d),
      B.component v ζ σ = lam * gaugeVertex A (torusEdgeGaugeOfHV A hUA X Y) v
        (fun ie => Fin.cast (congr_fun hbond.symm ie.val) (ζ ie)) σ := fun v ζ σ => by
    have h := hPV v (fun ie => Fin.cast (congr_fun hbond.symm ie.val) (ζ ie)) σ
    rwa [hcast v ζ] at h
  have hPV'_B : ∀ (v : TorusVertex width height) (ζ : LocalVirtualConfig B v) (σ : Fin d),
      B.component v ζ σ = lam' * gaugeVertex A (torusEdgeGaugeOfHV A hUA X' Y') v
        (fun ie => Fin.cast (congr_fun hbond.symm ie.val) (ζ ie)) σ := fun v ζ σ => by
    have h := hPV' v (fun ie => Fin.cast (congr_fun hbond.symm ie.val) (ζ ie)) σ
    rwa [hcast v ζ] at h
  obtain ⟨cx, hcx⟩ := torusGauge_unique_scalar_of_perVertex hB hA hBn hAn hw hh
    hbond.symm hAB.symm hd (torusEdgeGaugeOfHV A hUA X Y) (torusEdgeGaugeOfHV A hUA X' Y')
    hPV_B hlam hPV'_B hlam' (torusRightEdge 0)
  obtain ⟨cy, hcy⟩ := torusGauge_unique_scalar_of_perVertex hB hA hBn hAn hw hh
    hbond.symm hAB.symm hd (torusEdgeGaugeOfHV A hUA X Y) (torusEdgeGaugeOfHV A hUA X' Y')
    hPV_B hlam hPV'_B hlam' (torusUpEdge 0)
  rw [torusEdgeGaugeOfHV_rightEdge_zero A hUA (by omega),
    torusEdgeGaugeOfHV_rightEdge_zero A hUA (by omega)] at hcx
  rw [torusEdgeGaugeOfHV_upEdge_zero A hUA (by omega),
    torusEdgeGaugeOfHV_upEdge_zero A hUA (by omega)] at hcy
  have hXinv := gl_inv_coe_smul (W := (glTranspose X)⁻¹) (W' := (glTranspose X')⁻¹) hcx
  rw [inv_inv, inv_inv, glTranspose_coe, glTranspose_coe] at hXinv
  have hXeq : X'.val = ((cx⁻¹ : ℂˣ) : ℂ) • X.val := by
    have htr := congrArg Matrix.transpose hXinv
    rwa [Matrix.transpose_transpose, Matrix.transpose_smul, Matrix.transpose_transpose] at htr
  exact ⟨cx⁻¹, cy, hXeq, hcy⟩

end SingleHVMatrices

/-! ### Explicit four-leg component form on the torus -/

section FourLegForm

variable {width height d : ℕ} [NeZero width] [NeZero height]
variable [Fact (2 < width)] [Fact (2 < height)]
local instance : Fact (1 < width) := ⟨by have := Fact.out (p := 2 < width); omega⟩
local instance : Fact (1 < height) := ⟨by have := Fact.out (p := 2 < height); omega⟩

/-- At every torus site `p` (interior or seam), `gaugeVertex A (torusEdgeGaugeOfHV A hU X Y)`
in canonical four-leg coordinates `(north, east, south, west)` is the local four-leg action
`(Y on north)(Y⁻¹ on south)(X on west)(X⁻¹ on east)`.

Source: arXiv:1804.04964, Section 3, Theorem 3, lines 1453--1471 of
`Papers/1804.04964/paper_normal.tex`. -/
theorem gaugeVertex_torusEdgeGaugeOfHV_fourLeg
    (A : Tensor (torusGraph width height) d)
    (hU : TorusUniformBondDim A.bondDim
      (A.bondDim (torusRightEdge 0)) (A.bondDim (torusUpEdge 0)))
    (X : GL (Fin (A.bondDim (torusRightEdge 0))) ℂ)
    (Y : GL (Fin (A.bondDim (torusUpEdge 0))) ℂ)
    (p : TorusVertex width height)
    (η : (i : Fin 4) → Fin (torusFourLegBondDim A i)) (σ : Fin d) :
    gaugeVertex A (torusEdgeGaugeOfHV A hU X Y) p (torusFourLegConfigEquiv A hU p η) σ =
      ∑ ξ : (i : Fin 4) → Fin (torusFourLegBondDim A i),
        Y.val (η 0) (ξ 0) * (X⁻¹).val (ξ 1) (η 1) *
          (Y⁻¹).val (ξ 2) (η 2) * X.val (η 3) (ξ 3) *
          A.component p (torusFourLegConfigEquiv A hU p ξ) σ := by
  classical
  have hw2 : 2 < width := Fact.out
  have hh2 : 2 < height := Fact.out
  let e := torusFourLegConfigEquiv A hU p
  unfold gaugeVertex
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun ξ _ => congrArg (· * _) ?_
  rw [← (torusIncidentLegEquiv p).prod_comp, Fin.prod_univ_four]
  have h0 : edgeGaugeAt A (torusEdgeGaugeOfHV A hU X Y) p (torusIncidentLeg p 0)
      (e η (torusIncidentLeg p 0)) (e ξ (torusIncidentLeg p 0)) = Y.val (η 0) (ξ 0) := by
    change edgeGaugeAt A (torusEdgeGaugeOfHV A hU X Y) p (torusTopLeg p) _ _ = _
    rw [edgeGaugeAt_torusEdgeGaugeOfHV_top A hU hh2 X Y p,
      torusFourLegConfigEquiv_apply_leg A hU p η 0,
      torusFourLegConfigEquiv_apply_leg A hU p ξ 0, glReindex_coe]; rfl
  have h1 : edgeGaugeAt A (torusEdgeGaugeOfHV A hU X Y) p (torusIncidentLeg p 1)
      (e η (torusIncidentLeg p 1)) (e ξ (torusIncidentLeg p 1)) = (X⁻¹).val (ξ 1) (η 1) := by
    change edgeGaugeAt A (torusEdgeGaugeOfHV A hU X Y) p (torusRightLeg p) _ _ = _
    rw [edgeGaugeAt_torusEdgeGaugeOfHV_right A hU hw2 X Y p,
      torusFourLegConfigEquiv_apply_leg A hU p η 1,
      torusFourLegConfigEquiv_apply_leg A hU p ξ 1, glReindex_coe]
    change ((glTranspose X)⁻¹).val (η 1) (ξ 1) = _
    rw [glTranspose_inv, glTranspose_coe]; rfl
  have h2 : edgeGaugeAt A (torusEdgeGaugeOfHV A hU X Y) p (torusIncidentLeg p 2)
      (e η (torusIncidentLeg p 2)) (e ξ (torusIncidentLeg p 2)) = (Y⁻¹).val (ξ 2) (η 2) := by
    change edgeGaugeAt A (torusEdgeGaugeOfHV A hU X Y) p (torusDownLeg p) _ _ = _
    rw [edgeGaugeAt_torusEdgeGaugeOfHV_down A hU hh2 X Y p,
      torusFourLegConfigEquiv_apply_leg A hU p η 2,
      torusFourLegConfigEquiv_apply_leg A hU p ξ 2, glReindex_coe]
    change ((glTranspose Y)⁻¹).val (η 2) (ξ 2) = _
    rw [glTranspose_inv, glTranspose_coe]; rfl
  have h3 : edgeGaugeAt A (torusEdgeGaugeOfHV A hU X Y) p (torusIncidentLeg p 3)
      (e η (torusIncidentLeg p 3)) (e ξ (torusIncidentLeg p 3)) = X.val (η 3) (ξ 3) := by
    change edgeGaugeAt A (torusEdgeGaugeOfHV A hU X Y) p (torusLeftLeg p) _ _ = _
    rw [edgeGaugeAt_torusEdgeGaugeOfHV_left A hU hw2 X Y p,
      torusFourLegConfigEquiv_apply_leg A hU p η 3,
      torusFourLegConfigEquiv_apply_leg A hU p ξ 3, glReindex_coe]; rfl
  exact congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·) h0 h1) h2) h3

/-- **Fundamental Theorem for normal square-lattice PEPS (explicit four-leg form).**

Under the hypotheses of Theorem 3 (`width, height ≥ 7`, translation invariance,
injective `2 × 3` and `3 × 2` rectangles, same state), there exist `hbond`, one horizontal
matrix `X`, one vertical matrix `Y`, and a scalar `λ` with `λ^{width·height} = 1` such that
at every site `p` in canonical four-leg coordinates `(north, east, south, west)`:
`B_p(η; σ) = λ ∑_ξ Y(η₀, ξ₀) X⁻¹(ξ₁, η₁) Y⁻¹(ξ₂, η₂) X(η₃, ξ₃) *`
`A_p(ξ; σ)`.

Source: arXiv:1804.04964, Section 3, Theorem 3, lines 1451--1472 of
`Papers/1804.04964/paper_normal.tex`. -/
theorem fundamentalTheorem_normalSquarePEPS_fourLeg
    {A B : Tensor (torusGraph width height) d}
    (hA : IsTorusTranslationInvariant A) (hB : IsTorusTranslationInvariant B)
    (hAn : IsNormalTorusRectanglePEPS A) (hBn : IsNormalTorusRectanglePEPS B)
    (hw : 7 ≤ width) (hh : 7 ≤ height) (hAB : SameState A B) :
    let hUA := torusUniformBondDim_of_translationInvariant hA
    ∃ (hbond : A.bondDim = B.bondDim)
      (X : GL (Fin (A.bondDim (torusRightEdge 0))) ℂ)
      (Y : GL (Fin (A.bondDim (torusUpEdge 0))) ℂ)
      (lam : ℂ),
      lam ^ (width * height) = 1 ∧
      ∀ (p : TorusVertex width height)
        (η : (i : Fin 4) → Fin (torusFourLegBondDim A i)) (σ : Fin d),
        B.component p
          (fun ie => Fin.cast (congr_fun hbond ie.val) (torusFourLegConfigEquiv A hUA p η ie)) σ =
          lam * ∑ ξ : (i : Fin 4) → Fin (torusFourLegBondDim A i),
            Y.val (η 0) (ξ 0) * (X⁻¹).val (ξ 1) (η 1) *
              (Y⁻¹).val (ξ 2) (η 2) * X.val (η 3) (ξ 3) *
              A.component p (torusFourLegConfigEquiv A hUA p ξ) σ := by
  intro hUA
  obtain ⟨hbond, X, Y, lam, hlam, hPV⟩ :=
    fundamentalTheorem_normalSquarePEPS hA hB hAn hBn hw hh hAB
  refine ⟨hbond, X, Y, lam, hlam, fun p η σ => ?_⟩
  rw [hPV p (torusFourLegConfigEquiv A hUA p η) σ,
    gaugeVertex_torusEdgeGaugeOfHV_fourLeg A hUA X Y p η σ]

end FourLegForm

end PEPS
end TNLean
