/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.FundamentalTheorem.Injective.EndOperationComposition
public import TNLean.PEPS.FundamentalTheorem.Torus.Window.BondUniform
public import TNLean.PEPS.FundamentalTheorem.Torus.Window.EndPairCrossing
public import TNLean.PEPS.FundamentalTheorem.Normal.RegionInsertion.WindowExtension
public import TNLean.PEPS.Injectivity.Region.DisjointUnion
public import TNLean.PEPS.Tensor.Torus.TorusTranslationInvariant
import TNLean.PEPS.FundamentalTheorem.Injective.TwoBlockTensor

/-!
# The virtual operation on the staircase reference edge

The two end windows of the horizontal staircase are joined by the reference edge alone and are
translates of each other. For a translation-invariant tensor the products of bond dimensions over
their boundaries therefore agree, and
`TNLean.PEPS.IsSingleBondPair.existsUnique_virtualOperation` gives the matrix on the reference
edge.

## References

* [Molnár, Garre-Rubio, Pérez-García, Schuch, Cirac, *Normal projected entangled pair states
  generating the same state*, arXiv:1804.04964, Lemma 5 at lines 2213--2252 and the comparison of
  the two highlighted regions at lines 2415--2444 of
  `Papers/1804.04964/paper_normal.tex`](https://arxiv.org/abs/1804.04964); the derivation in
  `docs/paper-gaps/peps_normal_ft_2d_overlap.tex`, Step 4.
-/

@[expose] public section

open ManyBody (Edge)

open scoped BigOperators Matrix

namespace TNLean
namespace PEPS

variable {width height : ℕ} [NeZero width] [NeZero height]
variable [Fact (1 < width)] [Fact (1 < height)]
variable {d : ℕ}

/-- **The unique staircase virtual operation obtained from `O₁` and `O₃ᵀ`.**

Apply `O₁` and `O₃` to the genuine blocked tensors of the two highlighted end windows.  If the
resulting inserts have equal open extensions to their end pair, there is a unique matrix `X` on
the reference edge.  Holding the external boundary labels fixed, `O₁` realizes `X` in the
left-factor orientation and `O₃` realizes `X` in the source's transposed right-factor orientation.

This is the physical-operation form of the two-dimensional ``compare the two ends'' step.  The
composition laws for these two relations are
`IsO1VirtualOperation.mul` and `IsO3TransposeVirtualOperation.mul`.

Source: arXiv:1804.04964, Lemma 5, lines 2213--2252, and the two-dimensional end-window
comparison at lines 2415--2444 of `Papers/1804.04964/paper_normal.tex`. -/
theorem existsUnique_virtualOperation_of_horizontalStaircaseEndPhysicalOperations
    (A : Tensor (torusGraph width height) d) {L K a b : ℕ}
    (hTI : IsTorusTranslationInvariant A)
    (hL : 0 < L) (hK : 0 < K) (ha0 : 1 ≤ a)
    (haw : a + 2 * L ≤ width) (hbh : b + 2 * K - 1 ≤ height)
    (hpos : ∀ eg : Edge (torusGraph width height), 0 < A.bondDim eg)
    (hleftInjective : RegionBlockedTensorInjective (G := torusGraph width height) A
      (horizontalStaircaseLeftWindow ((a : ZMod width), (b : ZMod height)) L K))
    (hrightInjective : RegionBlockedTensorInjective (G := torusGraph width height) A
      (horizontalStaircaseRightWindow ((a : ZMod width), (b : ZMod height)) L K))
    (O₁ : Module.End ℂ
      (RegionPhysicalConfig (V := TorusVertex width height) (d := d)
        (horizontalStaircaseLeftWindow
          ((a : ZMod width), (b : ZMod height)) L K) → ℂ))
    (O₃ : Module.End ℂ
      (RegionPhysicalConfig (V := TorusVertex width height) (d := d)
        (horizontalStaircaseRightWindow
          ((a : ZMod width), (b : ZMod height)) L K) → ℂ))
    (heq :
      extendInsert (G := torusGraph width height)
          (horizontalStaircaseLeftWindow_subset_endPair
            ((a : ZMod width), (b : ZMod height)))
          (fun μ ↦ O₁ (regionBlockedWeight (G := torusGraph width height) A
            (horizontalStaircaseLeftWindow
              ((a : ZMod width), (b : ZMod height)) L K) μ)) =
        extendInsert (G := torusGraph width height)
          (horizontalStaircaseRightWindow_subset_endPair
            ((a : ZMod width), (b : ZMod height)))
          (fun μ ↦ O₃ (regionBlockedWeight (G := torusGraph width height) A
            (horizontalStaircaseRightWindow
              ((a : ZMod width), (b : ZMod height)) L K) μ))) :
    let s : TorusVertex width height := ((a : ZMod width), (b : ZMod height))
    let Wleft := horizontalStaircaseLeftWindow s L K
    let Wright := horizontalStaircaseRightWindow s L K
    let h := isSingleBondPair_horizontalStaircaseEndWindows
      (width := width) (height := height) hL hK ha0 haw hbh
    ∃! X : Matrix
        (Fin (A.bondDim (horizontalStaircaseReferenceEdge s L K)))
        (Fin (A.bondDim (horizontalStaircaseReferenceEdge s L K))) ℂ,
      (∀ etaLeft : AwayBoundaryConfig A Wleft h.bond,
        IsO1VirtualOperation
          (fun k : Fin (A.bondDim (horizontalStaircaseReferenceEdge s L K)) ↦
            regionBlockedWeight (G := torusGraph width height) A Wleft
              ((regionBoundaryConfigSplitAt A Wleft h.bond).symm (k, etaLeft))) O₁ X) ∧
      ∀ etaRight : AwayBoundaryConfig A Wright h.symm.bond,
        IsO3TransposeVirtualOperation
          (fun k : Fin (A.bondDim (horizontalStaircaseReferenceEdge s L K)) ↦
            regionBlockedWeight (G := torusGraph width height) A Wright
              ((regionBoundaryConfigSplitAt A Wright h.symm.bond).symm (k, etaRight))) O₃ X := by
  have hprod (W : Finset (TorusVertex width height)) :=
    Finset.prod_filter_mul_prod_filter_not Finset.univ
      (fun f : Edge (torusGraph width height) ↦
        ManyBody.IsRegionBoundaryEdge (G := torusGraph width height) W f) A.bondDim
  have hbond := (hprod
    (horizontalStaircaseLeftWindow ((a : ZMod width), (b : ZMod height)) L K)).trans (hprod
    (horizontalStaircaseRightWindow ((a : ZMod width), (b : ZMod height)) L K)).symm
  have hint : regionInteriorBondProd (G := torusGraph width height) A
        (horizontalStaircaseLeftWindow ((a : ZMod width), (b : ZMod height)) L K) =
      regionInteriorBondProd (G := torusGraph width height) A
        (horizontalStaircaseRightWindow ((a : ZMod width), (b : ZMod height)) L K) :=
    regionInteriorBondProd_torusArcRectangle_eq hTI _ _ L K
  rw [← regionInteriorBondProd, ← regionInteriorBondProd, hint] at hbond
  exact (isSingleBondPair_horizontalStaircaseEndWindows hL hK ha0 haw
    hbh).existsUnique_virtualOperation A hpos
      (Nat.eq_of_mul_eq_mul_right (regionInteriorBondProd_pos A _ hpos) hbond)
      hleftInjective hrightInjective O₁ O₃ heq

end PEPS
end TNLean
