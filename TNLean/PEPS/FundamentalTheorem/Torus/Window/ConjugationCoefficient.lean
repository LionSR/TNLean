/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.FundamentalTheorem.Torus.Window.BondInsertedRegion
public import TNLean.PEPS.FundamentalTheorem.Torus.Window.WindowComplement
public import TNLean.PEPS.FundamentalTheorem.Torus.TorusEdgeGaugeCovariance
public import TNLean.PEPS.FundamentalTheorem.Normal.RegionInsertion.CoefficientTransfer

/-!
# The coefficient-identity witness on a single window

The two-dimensional strengthening of the normal PEPS Fundamental Theorem
(arXiv:1804.04964, the corollary at lines 2297--2318 of
`Papers/1804.04964/paper_normal.tex`) yields a single-bond *conjugation* coefficient identity on the
reference edge `e`: inserting `M` into `A` over the left end window matches inserting the conjugate
into `B`, for an invertible gauge `Z`.  This file turns that identity into an
`EdgeCoeffIdentityWitness` whose region is the left end window.  The witness also requires that the
complement of the region be injective.  At the minimal torus size $(2L+1)\times(2K+1)$ this holds
for a single window (`regionBlockedTensorInjective_windowComplement`), but not for the rectangle
used in the proof of Theorem 3.

* `TNLean.PEPS.windowEdgeCoeffIdentityWitness`: the witness from injectivity of the window and of
  its complement.
* `TNLean.PEPS.windowEdgeCoeffIdentityWitness_of_hypotheses`: the witness from injectivity of the
  `L × K` windows.

## References

* [Molnár, Garre-Rubio, Pérez-García, Schuch, Cirac, *Normal projected entangled pair states
  generating the same state*, arXiv:1804.04964, the corollary and proof sketch at lines
  2296--2445 of `Papers/1804.04964/paper_normal.tex`](https://arxiv.org/abs/1804.04964); the
  filled-in derivation in `docs/paper-gaps/peps_normal_ft_2d_overlap.tex`, Steps 4--5.
-/

@[expose] public section

open ManyBody (Edge)
open scoped BigOperators Matrix

namespace TNLean

section WindowWitness

namespace PEPS

variable {width height d : ℕ} [NeZero width] [NeZero height]
  [Fact (1 < width)] [Fact (1 < height)]

/-- **The window-region coefficient-identity witness.**

For two torus tensors `A`, `B` with the left end window of the staircase around the reference edge
`e` injective for `B` (`hRB`) and its host injective for `B` (`hCB`, available at the minimal size
by `regionBlockedTensorInjective_windowComplement`), positive bonds for `B`, and the single-bond
conjugation coefficient identity on `e` realized by a gauge `Z` (`hid`), the data assemble into an
`EdgeCoeffIdentityWitness` whose region is the left end
window.  The reference gauge is taken to be `Z` as well, so both witness identities are `hid`.

Source: arXiv:1804.04964, Section 3, proof of Theorem 3, lines 1449--1572 of
`Papers/1804.04964/paper_normal.tex`; the corollary at lines 2297--2318;
`docs/paper-gaps/peps_normal_ft_2d_overlap.tex`, Step 5. -/
noncomputable def windowEdgeCoeffIdentityWitness
    {A B : Tensor (torusGraph width height) d} {L K a b : ℕ}
    (hL : 0 < L) (hK : 0 < K) (ha0 : 1 ≤ a)
    (haw : a + 2 * L ≤ width) (hbh : b + 2 * K - 1 ≤ height)
    (Z : GL (Fin (B.bondDim (horizontalStaircaseReferenceEdge
        ((a : ZMod width), (b : ZMod height)) L K))) ℂ)
    (hE : A.bondDim (horizontalStaircaseReferenceEdge ((a : ZMod width), (b : ZMod height)) L K) =
      B.bondDim (horizontalStaircaseReferenceEdge ((a : ZMod width), (b : ZMod height)) L K))
    (hRB : RegionBlockedTensorInjective (G := torusGraph width height) B
      (horizontalStaircaseLeftWindow ((a : ZMod width), (b : ZMod height)) L K))
    (hCB : RegionBlockedTensorInjective (G := torusGraph width height) B
      (Finset.univ \ horizontalStaircaseLeftWindow ((a : ZMod width), (b : ZMod height)) L K))
    (hposB : ∀ g : Edge (torusGraph width height), 0 < B.bondDim g)
    (hid : ∀ (M : Matrix (Fin (A.bondDim (horizontalStaircaseReferenceEdge
        ((a : ZMod width), (b : ZMod height)) L K)))
        (Fin (A.bondDim (horizontalStaircaseReferenceEdge
          ((a : ZMod width), (b : ZMod height)) L K))) ℂ)
      (σ : RegionPhysicalConfig (V := TorusVertex width height) (d := d)
        (horizontalStaircaseLeftWindow ((a : ZMod width), (b : ZMod height)) L K))
      (τ : RegionPhysicalConfig (V := TorusVertex width height) (d := d)
        (Finset.univ \ horizontalStaircaseLeftWindow ((a : ZMod width), (b : ZMod height)) L K)),
      regionInsertedCoeff (G := torusGraph width height) A
          (horizontalStaircaseLeftWindow ((a : ZMod width), (b : ZMod height)) L K)
          ⟨_, isRegionBoundaryEdge_horizontalStaircaseLeftWindow_referenceEdge A hL hK ha0 haw hbh⟩
          M σ τ =
        regionInsertedCoeff (G := torusGraph width height) B
          (horizontalStaircaseLeftWindow ((a : ZMod width), (b : ZMod height)) L K)
          ⟨_, isRegionBoundaryEdge_horizontalStaircaseLeftWindow_referenceEdge A hL hK ha0 haw hbh⟩
          ((Z : Matrix _ _ ℂ) * Matrix.reindexAlgEquiv ℂ ℂ (finCongr hE) M *
            (↑Z⁻¹ : Matrix _ _ ℂ)) σ τ) :
    EdgeCoeffIdentityWitness A B
      (horizontalStaircaseReferenceEdge ((a : ZMod width), (b : ZMod height)) L K) Z Z hE where
  region := horizontalStaircaseLeftWindow ((a : ZMod width), (b : ZMod height)) L K
  isBoundary := isRegionBoundaryEdge_horizontalStaircaseLeftWindow_referenceEdge A hL hK ha0 haw hbh
  hRB := hRB
  hCB := hCB
  hposB := hposB
  hidZ := hid
  hidZref := hid

/-- **The window-region witness from the window injectivity hypotheses.**

The specialization of `windowEdgeCoeffIdentityWitness` under the one-orientation window injectivity
hypotheses for `B`, with union closure derived from the positive bonds.  The declaration also
assumes positive `L` and `K`, the placement bounds for the staircase, the minimal torus bounds
$2L+1\le\mathrm{width}$ and $2K+1\le\mathrm{height}$, positive bond dimensions for `B`, an
identification `hE` of the reference bond dimensions of `A` and `B`, and the single-bond
conjugation coefficient identity `hid`.  The window and host injectivity
conditions required by `windowEdgeCoeffIdentityWitness` then follow from the window hypotheses and
`regionBlockedTensorInjective_windowComplement`.

Source: arXiv:1804.04964, Section 3, proof of Theorem 3, lines 1449--1572 of
`Papers/1804.04964/paper_normal.tex`; the corollary at lines 2297--2318;
`docs/paper-gaps/peps_normal_ft_2d_overlap.tex`, Step 5. -/
noncomputable def windowEdgeCoeffIdentityWitness_of_hypotheses
    {A B : Tensor (torusGraph width height) d} {L K a b : ℕ}
    (hB : NormalTorusArcWindowInjectivityHypotheses L K
      (regionInjectivityDataOf (G := torusGraph width height) B))
    (hL : 0 < L) (hK : 0 < K) (ha0 : 1 ≤ a)
    (haw : a + 2 * L ≤ width) (hbh : b + 2 * K - 1 ≤ height)
    (hxw : 2 * L + 1 ≤ width) (hyh : 2 * K + 1 ≤ height)
    (Z : GL (Fin (B.bondDim (horizontalStaircaseReferenceEdge
        ((a : ZMod width), (b : ZMod height)) L K))) ℂ)
    (hE : A.bondDim (horizontalStaircaseReferenceEdge ((a : ZMod width), (b : ZMod height)) L K) =
      B.bondDim (horizontalStaircaseReferenceEdge ((a : ZMod width), (b : ZMod height)) L K))
    (hposB : ∀ g : Edge (torusGraph width height), 0 < B.bondDim g)
    (hid : ∀ (M : Matrix (Fin (A.bondDim (horizontalStaircaseReferenceEdge
        ((a : ZMod width), (b : ZMod height)) L K)))
        (Fin (A.bondDim (horizontalStaircaseReferenceEdge
          ((a : ZMod width), (b : ZMod height)) L K))) ℂ)
      (σ : RegionPhysicalConfig (V := TorusVertex width height) (d := d)
        (horizontalStaircaseLeftWindow ((a : ZMod width), (b : ZMod height)) L K))
      (τ : RegionPhysicalConfig (V := TorusVertex width height) (d := d)
        (Finset.univ \ horizontalStaircaseLeftWindow ((a : ZMod width), (b : ZMod height)) L K)),
      regionInsertedCoeff (G := torusGraph width height) A
          (horizontalStaircaseLeftWindow ((a : ZMod width), (b : ZMod height)) L K)
          ⟨_, isRegionBoundaryEdge_horizontalStaircaseLeftWindow_referenceEdge A (by omega)
            (by omega) ha0 haw hbh⟩ M σ τ =
        regionInsertedCoeff (G := torusGraph width height) B
          (horizontalStaircaseLeftWindow ((a : ZMod width), (b : ZMod height)) L K)
          ⟨_, isRegionBoundaryEdge_horizontalStaircaseLeftWindow_referenceEdge A (by omega)
            (by omega) ha0 haw hbh⟩
          ((Z : Matrix _ _ ℂ) * Matrix.reindexAlgEquiv ℂ ℂ (finCongr hE) M *
            (↑Z⁻¹ : Matrix _ _ ℂ)) σ τ) :
    EdgeCoeffIdentityWitness A B
      (horizontalStaircaseReferenceEdge ((a : ZMod width), (b : ZMod height)) L K) Z Z hE :=
  windowEdgeCoeffIdentityWitness (by omega) (by omega) ha0 haw hbh Z hE
    (by
      have hi := hB.horizontalStaircaseLeftWindow_injective ((a : ZMod width), (b : ZMod height))
      rwa [regionInjectivityDataOf_isInjective] at hi)
    (hB.regionBlockedTensorInjective_windowComplement hposB hL hK hxw hyh _)
    hposB hid

end PEPS

end WindowWitness

end TNLean
