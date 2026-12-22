/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.PEPS.FundamentalTheorem.Torus.Window.BondInsertedRegion
import TNLean.PEPS.FundamentalTheorem.Torus.Window.WindowComplement
import TNLean.PEPS.FundamentalTheorem.Torus.TorusEdgeGaugeCovariance
import TNLean.PEPS.FundamentalTheorem.Normal.RegionInsertion.BlockEndpointInversion

/-!
# The window-region conjugation coefficient identity from a coefficient transfer

The two-dimensional strengthening of the normal PEPS Fundamental Theorem
(arXiv:1804.04964, the corollary at lines 2297--2318 of
`Papers/1804.04964/paper_normal.tex`) feeds the window-region witness
`windowEdgeCoeffIdentityWitness` a single-bond *conjugation* coefficient identity on the reference
edge `e`: inserting `M` into `A` over the left end window matches inserting the conjugate into `B`,
for an invertible gauge `Z`.  This file produces that conjugation identity from the
*coefficient-transfer* data the staircase route supplies, reusing the unconditional region-level
algebra of `RegionInsertionTransfer`.

## The reduction

The per-edge gauge read-off `exists_regionEdgeGauge_of_coeffTransfer`
(`TNLean/PEPS/FundamentalTheorem/Normal/RegionInsertion/BlockEndpointInversion.lean`) turns three
inputs on the left end window `W`, taken at the reference edge `e`, into the gauge `Z` and the
conjugation form of the forward transfer:

* `htransferAB`: for each inserted matrix `M`, a matrix `N` on `B` with matching region-inserted
  coefficient on `W` (the cross-tensor coefficient transfer);
* `htransferBA`: the reverse transfer;
* `hmul`: multiplicativity of the chosen forward transfer `coeffTransferMap`.

Everything else --- region injectivity of `W`, host injectivity of `univ \ W`, additivity,
homogeneity, identity-preservation, and the two-sided inverse --- is the unconditional region-level
machinery of `RegionInsertionTransfer`, available at the corollary's minimal size because the host
of a *single window* is injective there (the landed `regionBlockedTensorInjective_windowComplement`,
in contrast to the host of the rectangle red block, which is not).  The forward transfer's
coefficient-matching field then is exactly the witness's conjugation identity once the gauge form of
`exists_regionEdgeGauge_of_coeffTransfer` is substituted.

The two genuine inputs `htransferAB`/`htransferBA` and `hmul` are the staircase residual recorded in
`docs/paper-gaps/peps_normal_ft_2d_overlap.tex`, §5.1: the coefficient transfer is the single-bond
peeling of the end-pair equality coupled across `A` and `B`, and the multiplicativity is the
homomorphism the single-crossing geometry yields in place of the edge-middle injectivity the
rectangle route uses (which fails at the minimal size).  Given them, the window witness assembles
unconditionally, which is the §5.2 packaging.

It also contains the following results.

* `TNLean.PEPS.windowEdgeCoeffIdentityWitness`,
  `TNLean.PEPS.windowEdgeCoeffIdentityWitness_of_hypotheses`: the window-region witness
  packaging at the minimal torus size $(2L+1)\times(2K+1)$.
* `TNLean.PEPS.windowRegionInsertedCoeff_injective`,
  `TNLean.PEPS.exists_windowEdgeCoeffIdentityWitness_of_realizes`: a conditional window-region
  witness from single-vertex realization.

## References

* [Molnár, Garre-Rubio, Pérez-García, Schuch, Cirac, *Normal projected entangled pair states
  generating the same state*, arXiv:1804.04964, the corollary and proof sketch at lines
  2296--2445 of `Papers/1804.04964/paper_normal.tex`](https://arxiv.org/abs/1804.04964); the
  filled-in derivation in `docs/paper-gaps/peps_normal_ft_2d_overlap.tex`, §5.1--5.2.
-/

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
conjugation coefficient identity on `e` realized by a gauge `Z` (`hid`, the §5.1 peeling supplied
as a hypothesis), the data assemble into an `EdgeCoeffIdentityWitness` whose region is the left end
window.  The reference gauge is taken to be `Z` as well, so both witness identities are `hid`.

This is the form described in §5.2 of the gap note: the witness fields other than the conjugation
identity are the established window geometry and host injectivity at the minimal size; the identity
itself is the single-bond peeling of `docs/paper-gaps/peps_normal_ft_2d_overlap.tex`, §5.1.  The
window region's host injectivity is what makes a single window a valid witness region at the
corollary's minimal size, in place of the rectangle red block whose host fails there.

Source: arXiv:1804.04964, Section 3, proof of Theorem 3, lines 1449--1572 of
`Papers/1804.04964/paper_normal.tex`; the corollary at lines 2297--2318;
`docs/paper-gaps/peps_normal_ft_2d_overlap.tex`, §5.2. -/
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
conjugation coefficient identity `hid` (the §5.1 peeling).  The window and host injectivity
conditions required by `windowEdgeCoeffIdentityWitness` then follow from the window hypotheses and
`regionBlockedTensorInjective_windowComplement`.

Source: arXiv:1804.04964, Section 3, proof of Theorem 3, lines 1449--1572 of
`Papers/1804.04964/paper_normal.tex`; the corollary at lines 2297--2318;
`docs/paper-gaps/peps_normal_ft_2d_overlap.tex`, §5.2. -/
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

section ConjugationCoefficient

namespace PEPS

/-! ### The conjugation coefficient identity from a coefficient transfer

The per-edge gauge read-off `exists_regionEdgeGauge_of_coeffTransfer` of
`TNLean/PEPS/FundamentalTheorem/Normal/RegionInsertion/BlockEndpointInversion.lean` turns the
coefficient-transfer data on any region `R` at a boundary edge `f` --- the forward and backward
transfers and the forward multiplicativity --- into a gauge `Z` and the conjugation form of the
forward transfer.  Substituting that gauge form into the forward transfer's coefficient-matching
field (`RegionInsertionTransfer.fwd_coeff`) gives the witness's conjugation coefficient identity
directly, with no region-specific input. -/

section Generic

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}

/-- **The conjugation coefficient identity from a coefficient transfer.**

On any region `R` at a boundary edge `f`, with region and host injectivity of both tensors, positive
bonds, the same state, matched bond dimensions, the two cross-tensor coefficient transfers
`htransferAB`/`htransferBA`, and the forward-transfer multiplicativity `hmul`, there is a gauge `Z`
and an edge bond-dimension equality `hE` so that inserting `M` into `A` over `R` at `f` matches
inserting `Z · (reindex M) · Z⁻¹` into `B`.

The gauge and the conjugation form of the forward map come from
`exists_regionEdgeGauge_of_coeffTransfer`; the forward transfer's coefficient-matching field
(`RegionInsertionTransfer.fwd_coeff`) becomes the conjugation identity once the gauge form is
substituted.  All region-level algebra is unconditional on the region/host injectivity; the three
transfer inputs are the genuine content.

Source: arXiv:1804.04964, Section 3, Lemma `inj_isomorph`, lines 254--586 of
`Papers/1804.04964/paper_normal.tex`; `docs/paper-gaps/peps_normal_ft_2d_overlap.tex`, §5.1. -/
theorem exists_regionConjCoeffIdentity_of_coeffTransfer (A B : Tensor G d) (R : Finset V)
    (f : {f : Edge G // ManyBody.IsRegionBoundaryEdge (G := G) R f})
    (hRA : RegionBlockedTensorInjective (G := G) A R)
    (hCA : RegionBlockedTensorInjective (G := G) A (Finset.univ \ R))
    (hRB : RegionBlockedTensorInjective (G := G) B R)
    (hCB : RegionBlockedTensorInjective (G := G) B (Finset.univ \ R))
    (hAB : SameState A B) (hposA : ∀ e : Edge G, 0 < A.bondDim e)
    (hposB : ∀ e : Edge G, 0 < B.bondDim e) (hDim : A.bondDim = B.bondDim)
    (htransferAB : ∀ M : Matrix (Fin (A.bondDim f.val)) (Fin (A.bondDim f.val)) ℂ,
      ∃ N : Matrix (Fin (B.bondDim f.val)) (Fin (B.bondDim f.val)) ℂ,
        ∀ (σ : RegionPhysicalConfig (V := V) (d := d) R)
          (τ : RegionPhysicalConfig (V := V) (d := d) (Finset.univ \ R)),
          regionInsertedCoeff (G := G) A R f M σ τ =
            regionInsertedCoeff (G := G) B R f N σ τ)
    (htransferBA : ∀ N : Matrix (Fin (B.bondDim f.val)) (Fin (B.bondDim f.val)) ℂ,
      ∃ M : Matrix (Fin (A.bondDim f.val)) (Fin (A.bondDim f.val)) ℂ,
        ∀ (σ : RegionPhysicalConfig (V := V) (d := d) R)
          (τ : RegionPhysicalConfig (V := V) (d := d) (Finset.univ \ R)),
          regionInsertedCoeff (G := G) B R f N σ τ =
            regionInsertedCoeff (G := G) A R f M σ τ)
    (hmul : ∀ M M' : Matrix (Fin (A.bondDim f.val)) (Fin (A.bondDim f.val)) ℂ,
      coeffTransferMap (G := G) A B R f htransferAB (M * M') =
        coeffTransferMap (G := G) A B R f htransferAB M *
          coeffTransferMap (G := G) A B R f htransferAB M') :
    ∃ (hE : A.bondDim f.val = B.bondDim f.val) (Z : GL (Fin (B.bondDim f.val)) ℂ),
      ∀ (M : Matrix (Fin (A.bondDim f.val)) (Fin (A.bondDim f.val)) ℂ)
        (σ : RegionPhysicalConfig (V := V) (d := d) R)
        (τ : RegionPhysicalConfig (V := V) (d := d) (Finset.univ \ R)),
        regionInsertedCoeff (G := G) A R f M σ τ =
          regionInsertedCoeff (G := G) B R f
            ((Z : Matrix (Fin (B.bondDim f.val)) (Fin (B.bondDim f.val)) ℂ) *
                Matrix.reindexAlgEquiv ℂ ℂ (finCongr hE) M *
              (↑Z⁻¹ : Matrix (Fin (B.bondDim f.val)) (Fin (B.bondDim f.val)) ℂ)) σ τ := by
  obtain ⟨hE, Z, hZ⟩ := exists_regionEdgeGauge_of_coeffTransfer A B R f hRA hCA hRB hCB hAB
    hposA hposB hDim htransferAB htransferBA hmul
  refine ⟨hE, Z, fun M σ τ => ?_⟩
  -- The forward transfer matches the region-inserted coefficients (`fwd_coeff`); substituting its
  -- gauge form (`hZ`) gives the conjugation identity.
  have hfwd := (regionInsertionTransfer_of_coeffTransfer A B R f hRB hCB hAB hposB hDim
    htransferAB htransferBA hmul).fwd_coeff M σ τ
  rw [hZ M] at hfwd
  exact hfwd

/-- **The conjugation coefficient identity from a region-insertion transfer datum.**

The single-datum form of `exists_regionConjCoeffIdentity_of_coeffTransfer`: from a
`RegionInsertionTransfer` datum `T` on `R` at the boundary edge `f`, with region and host
injectivity of both tensors and positive bonds, there is a gauge `Z` and a bond-dimension equality
`hE` so that inserting `M` into `A` over `R` at `f` matches inserting the conjugate of `M` into
`B`.  The Skolem--Noether read-off `exists_regionEdgeGauge_of_transfer` gives `Z` with
`T.fwd M = Z · (reindex M) · Z⁻¹`; the datum's `fwd_coeff` field is the coefficient identity.

A `RegionInsertionTransfer` is the structured form of the three coefficient-transfer inputs ---
the forward and backward transfers and the forward multiplicativity --- which the staircase route
supplies on the window.  `regionInsertionTransfer_of_realizes` builds it from one region
physical-to-virtual realization in each direction, with no further hypothesis.

Source: arXiv:1804.04964, Section 3, Lemma `inj_isomorph`, lines 254--586 of
`Papers/1804.04964/paper_normal.tex`; `docs/paper-gaps/peps_normal_ft_2d_overlap.tex`, §5.1. -/
theorem exists_regionConjCoeffIdentity_of_transfer (A B : Tensor G d) (R : Finset V)
    (f : {f : Edge G // ManyBody.IsRegionBoundaryEdge (G := G) R f})
    (T : RegionInsertionTransfer (G := G) A B R f)
    (hRA : RegionBlockedTensorInjective (G := G) A R)
    (hCA : RegionBlockedTensorInjective (G := G) A (Finset.univ \ R))
    (hRB : RegionBlockedTensorInjective (G := G) B R)
    (hCB : RegionBlockedTensorInjective (G := G) B (Finset.univ \ R))
    (hposA : ∀ e : Edge G, 0 < A.bondDim e)
    (hposB : ∀ e : Edge G, 0 < B.bondDim e) :
    ∃ (hE : A.bondDim f.val = B.bondDim f.val) (Z : GL (Fin (B.bondDim f.val)) ℂ),
      ∀ (M : Matrix (Fin (A.bondDim f.val)) (Fin (A.bondDim f.val)) ℂ)
        (σ : RegionPhysicalConfig (V := V) (d := d) R)
        (τ : RegionPhysicalConfig (V := V) (d := d) (Finset.univ \ R)),
        regionInsertedCoeff (G := G) A R f M σ τ =
          regionInsertedCoeff (G := G) B R f
            ((Z : Matrix (Fin (B.bondDim f.val)) (Fin (B.bondDim f.val)) ℂ) *
                Matrix.reindexAlgEquiv ℂ ℂ (finCongr hE) M *
              (↑Z⁻¹ : Matrix (Fin (B.bondDim f.val)) (Fin (B.bondDim f.val)) ℂ)) σ τ := by
  obtain ⟨hE, Z, hZ⟩ := exists_regionEdgeGauge_of_transfer A B R f T hRA hCA hposA hRB hCB hposB
  refine ⟨hE, Z, fun M σ τ => ?_⟩
  have hfwd := T.fwd_coeff M σ τ
  rw [hZ M] at hfwd
  exact hfwd

end Generic

variable {width height d : ℕ} [NeZero width] [NeZero height]
  [Fact (1 < width)] [Fact (1 < height)]

/-- **The window-region conjugation coefficient identity from a coefficient transfer.**

The left-end-window instance of `exists_regionConjCoeffIdentity_of_coeffTransfer`: with the
staircase route's coefficient-transfer data on the left end window `W` at the reference edge `e`,
there is a gauge `Z` and an edge bond-dimension equality `hE` realizing the witness's conjugation
coefficient identity.  The host injectivity hypothesis `hCB` is the single-window host injectivity
available at the minimal size by `regionBlockedTensorInjective_windowComplement`, in contrast to the
rectangle red block's host, which fails there.  The three transfer inputs are the §5.1 staircase
residual; given them, the window witness's conjugation identity assembles unconditionally.

Source: arXiv:1804.04964, Section 3, Lemma `inj_isomorph`, lines 254--586 of
`Papers/1804.04964/paper_normal.tex`; the corollary at lines 2297--2318;
`docs/paper-gaps/peps_normal_ft_2d_overlap.tex`, §5.1--5.2. -/
theorem exists_windowConjCoeffIdentity_of_coeffTransfer
    {A B : Tensor (torusGraph width height) d} {L K a b : ℕ}
    (hL : 0 < L) (hK : 0 < K) (ha0 : 1 ≤ a)
    (haw : a + 2 * L ≤ width) (hbh : b + 2 * K - 1 ≤ height)
    (hRA : RegionBlockedTensorInjective (G := torusGraph width height) A
      (horizontalStaircaseLeftWindow ((a : ZMod width), (b : ZMod height)) L K))
    (hCA : RegionBlockedTensorInjective (G := torusGraph width height) A
      (Finset.univ \ horizontalStaircaseLeftWindow ((a : ZMod width), (b : ZMod height)) L K))
    (hRB : RegionBlockedTensorInjective (G := torusGraph width height) B
      (horizontalStaircaseLeftWindow ((a : ZMod width), (b : ZMod height)) L K))
    (hCB : RegionBlockedTensorInjective (G := torusGraph width height) B
      (Finset.univ \ horizontalStaircaseLeftWindow ((a : ZMod width), (b : ZMod height)) L K))
    (hAB : SameState A B)
    (hposA : ∀ g : Edge (torusGraph width height), 0 < A.bondDim g)
    (hposB : ∀ g : Edge (torusGraph width height), 0 < B.bondDim g)
    (hDim : A.bondDim = B.bondDim)
    (htransferAB : ∀ M : Matrix (Fin (A.bondDim
        (horizontalStaircaseReferenceEdge ((a : ZMod width), (b : ZMod height)) L K)))
        (Fin (A.bondDim
          (horizontalStaircaseReferenceEdge ((a : ZMod width), (b : ZMod height)) L K))) ℂ,
      ∃ N : Matrix (Fin (B.bondDim
          (horizontalStaircaseReferenceEdge ((a : ZMod width), (b : ZMod height)) L K)))
          (Fin (B.bondDim
            (horizontalStaircaseReferenceEdge ((a : ZMod width), (b : ZMod height)) L K))) ℂ,
        ∀ (σ : RegionPhysicalConfig (V := TorusVertex width height) (d := d)
            (horizontalStaircaseLeftWindow ((a : ZMod width), (b : ZMod height)) L K))
          (τ : RegionPhysicalConfig (V := TorusVertex width height) (d := d)
            (Finset.univ \
              horizontalStaircaseLeftWindow ((a : ZMod width), (b : ZMod height)) L K)),
          regionInsertedCoeff (G := torusGraph width height) A
              (horizontalStaircaseLeftWindow ((a : ZMod width), (b : ZMod height)) L K)
              ⟨_, isRegionBoundaryEdge_horizontalStaircaseLeftWindow_referenceEdge A hL hK ha0 haw
                hbh⟩ M σ τ =
            regionInsertedCoeff (G := torusGraph width height) B
              (horizontalStaircaseLeftWindow ((a : ZMod width), (b : ZMod height)) L K)
              ⟨_, isRegionBoundaryEdge_horizontalStaircaseLeftWindow_referenceEdge A hL hK ha0 haw
                hbh⟩ N σ τ)
    (htransferBA : ∀ N : Matrix (Fin (B.bondDim
        (horizontalStaircaseReferenceEdge ((a : ZMod width), (b : ZMod height)) L K)))
        (Fin (B.bondDim
          (horizontalStaircaseReferenceEdge ((a : ZMod width), (b : ZMod height)) L K))) ℂ,
      ∃ M : Matrix (Fin (A.bondDim
          (horizontalStaircaseReferenceEdge ((a : ZMod width), (b : ZMod height)) L K)))
          (Fin (A.bondDim
            (horizontalStaircaseReferenceEdge ((a : ZMod width), (b : ZMod height)) L K))) ℂ,
        ∀ (σ : RegionPhysicalConfig (V := TorusVertex width height) (d := d)
            (horizontalStaircaseLeftWindow ((a : ZMod width), (b : ZMod height)) L K))
          (τ : RegionPhysicalConfig (V := TorusVertex width height) (d := d)
            (Finset.univ \
              horizontalStaircaseLeftWindow ((a : ZMod width), (b : ZMod height)) L K)),
          regionInsertedCoeff (G := torusGraph width height) B
              (horizontalStaircaseLeftWindow ((a : ZMod width), (b : ZMod height)) L K)
              ⟨_, isRegionBoundaryEdge_horizontalStaircaseLeftWindow_referenceEdge A hL hK ha0 haw
                hbh⟩ N σ τ =
            regionInsertedCoeff (G := torusGraph width height) A
              (horizontalStaircaseLeftWindow ((a : ZMod width), (b : ZMod height)) L K)
              ⟨_, isRegionBoundaryEdge_horizontalStaircaseLeftWindow_referenceEdge A hL hK ha0 haw
                hbh⟩ M σ τ)
    (hmul : ∀ M M' : Matrix (Fin (A.bondDim
        (horizontalStaircaseReferenceEdge ((a : ZMod width), (b : ZMod height)) L K)))
        (Fin (A.bondDim
          (horizontalStaircaseReferenceEdge ((a : ZMod width), (b : ZMod height)) L K))) ℂ,
      coeffTransferMap (G := torusGraph width height) A B
          (horizontalStaircaseLeftWindow ((a : ZMod width), (b : ZMod height)) L K)
          ⟨_, isRegionBoundaryEdge_horizontalStaircaseLeftWindow_referenceEdge A hL hK ha0 haw
            hbh⟩ htransferAB (M * M') =
        coeffTransferMap (G := torusGraph width height) A B
            (horizontalStaircaseLeftWindow ((a : ZMod width), (b : ZMod height)) L K)
            ⟨_, isRegionBoundaryEdge_horizontalStaircaseLeftWindow_referenceEdge A hL hK ha0 haw
              hbh⟩ htransferAB M *
          coeffTransferMap (G := torusGraph width height) A B
            (horizontalStaircaseLeftWindow ((a : ZMod width), (b : ZMod height)) L K)
            ⟨_, isRegionBoundaryEdge_horizontalStaircaseLeftWindow_referenceEdge A hL hK ha0 haw
              hbh⟩ htransferAB M') :
    ∃ (hE : A.bondDim
          (horizontalStaircaseReferenceEdge ((a : ZMod width), (b : ZMod height)) L K) =
        B.bondDim (horizontalStaircaseReferenceEdge ((a : ZMod width), (b : ZMod height)) L K))
      (Z : GL (Fin (B.bondDim
        (horizontalStaircaseReferenceEdge ((a : ZMod width), (b : ZMod height)) L K))) ℂ),
      ∀ (M : Matrix (Fin (A.bondDim
          (horizontalStaircaseReferenceEdge ((a : ZMod width), (b : ZMod height)) L K)))
          (Fin (A.bondDim
            (horizontalStaircaseReferenceEdge ((a : ZMod width), (b : ZMod height)) L K))) ℂ)
        (σ : RegionPhysicalConfig (V := TorusVertex width height) (d := d)
          (horizontalStaircaseLeftWindow ((a : ZMod width), (b : ZMod height)) L K))
        (τ : RegionPhysicalConfig (V := TorusVertex width height) (d := d)
          (Finset.univ \ horizontalStaircaseLeftWindow ((a : ZMod width), (b : ZMod height)) L K)),
        regionInsertedCoeff (G := torusGraph width height) A
            (horizontalStaircaseLeftWindow ((a : ZMod width), (b : ZMod height)) L K)
            ⟨_, isRegionBoundaryEdge_horizontalStaircaseLeftWindow_referenceEdge A hL hK ha0 haw
              hbh⟩ M σ τ =
          regionInsertedCoeff (G := torusGraph width height) B
            (horizontalStaircaseLeftWindow ((a : ZMod width), (b : ZMod height)) L K)
            ⟨_, isRegionBoundaryEdge_horizontalStaircaseLeftWindow_referenceEdge A hL hK ha0 haw
              hbh⟩
            ((Z : Matrix _ _ ℂ) * Matrix.reindexAlgEquiv ℂ ℂ (finCongr hE) M *
              (↑Z⁻¹ : Matrix _ _ ℂ)) σ τ :=
  exists_regionConjCoeffIdentity_of_coeffTransfer A B
    (horizontalStaircaseLeftWindow ((a : ZMod width), (b : ZMod height)) L K)
    ⟨_, isRegionBoundaryEdge_horizontalStaircaseLeftWindow_referenceEdge A hL hK ha0 haw hbh⟩
    hRA hCA hRB hCB hAB hposA hposB hDim htransferAB htransferBA hmul

/-! ### The window witness from the coefficient transfer

Feeding the conjugation coefficient identity of `exists_windowConjCoeffIdentity_of_coeffTransfer`
to the window-region witness producer `windowEdgeCoeffIdentityWitness_of_hypotheses` discharges the
last hypothesis of the witness (the §5.1 peeling `hidZ`), so the witness assembles from the window
injectivity hypotheses and the coefficient-transfer data alone --- no `hidZ` supplied as a free
hypothesis.  This is the §5.2 packaging with the gauge `Z` produced internally.  The transfer-data
inputs `htransferAB`/`htransferBA`/`hmul` are the genuinely-new staircase residual recorded in
`docs/paper-gaps/peps_normal_ft_2d_overlap.tex`, §5.1; everything downstream of them is
mechanical. -/

/-- **The window-region witness from the coefficient transfer.**

With the arc-window injectivity hypotheses for both tensors, the size hypotheses,
matched bond dimensions, the same state, positive bonds, and the staircase route's
coefficient-transfer data on the left end window at the reference edge `e`, the reference edge
carries an `EdgeCoeffIdentityWitness` whose per-edge and reference gauges are both the gauge `Z`
read off the transfer.  The conjugation coefficient identity `hidZ` of the witness is supplied
by `exists_windowConjCoeffIdentity_of_coeffTransfer`, so no `hidZ` enters as a free hypothesis ---
the §5.2 packaging with the gauge produced from the staircase residual rather than assumed.

The region and host injectivity of the left end window are discharged at the minimal size from the
hypotheses (the host by `regionBlockedTensorInjective_windowComplement`); the gauge `Z`, the
bond-dimension equality, and the conjugation identity come from the coefficient transfer.

Source: arXiv:1804.04964, Section 3, proof of Theorem 3, lines 1449--1572 of
`Papers/1804.04964/paper_normal.tex`; the corollary at lines 2297--2318;
`docs/paper-gaps/peps_normal_ft_2d_overlap.tex`, §5.1--5.2. -/
theorem exists_windowEdgeCoeffIdentityWitness_of_coeffTransfer
    {A B : Tensor (torusGraph width height) d} {L K a b : ℕ}
    (hA : NormalTorusArcWindowInjectivityHypotheses L K
      (regionInjectivityDataOf (G := torusGraph width height) A))
    (hB : NormalTorusArcWindowInjectivityHypotheses L K
      (regionInjectivityDataOf (G := torusGraph width height) B))
    (hL : 2 ≤ L) (hK : 2 ≤ K) (ha0 : 1 ≤ a)
    (haw : a + 2 * L ≤ width) (hbh : b + 2 * K - 1 ≤ height)
    (hxw : 2 * L + 1 ≤ width) (hyh : 2 * K + 1 ≤ height)
    (hAB : SameState A B)
    (hposA : ∀ g : Edge (torusGraph width height), 0 < A.bondDim g)
    (hposB : ∀ g : Edge (torusGraph width height), 0 < B.bondDim g)
    (hDim : A.bondDim = B.bondDim)
    (htransferAB : ∀ M : Matrix (Fin (A.bondDim
        (horizontalStaircaseReferenceEdge ((a : ZMod width), (b : ZMod height)) L K)))
        (Fin (A.bondDim
          (horizontalStaircaseReferenceEdge ((a : ZMod width), (b : ZMod height)) L K))) ℂ,
      ∃ N : Matrix (Fin (B.bondDim
          (horizontalStaircaseReferenceEdge ((a : ZMod width), (b : ZMod height)) L K)))
          (Fin (B.bondDim
            (horizontalStaircaseReferenceEdge ((a : ZMod width), (b : ZMod height)) L K))) ℂ,
        ∀ (σ : RegionPhysicalConfig (V := TorusVertex width height) (d := d)
            (horizontalStaircaseLeftWindow ((a : ZMod width), (b : ZMod height)) L K))
          (τ : RegionPhysicalConfig (V := TorusVertex width height) (d := d)
            (Finset.univ \
              horizontalStaircaseLeftWindow ((a : ZMod width), (b : ZMod height)) L K)),
          regionInsertedCoeff (G := torusGraph width height) A
              (horizontalStaircaseLeftWindow ((a : ZMod width), (b : ZMod height)) L K)
              ⟨_, isRegionBoundaryEdge_horizontalStaircaseLeftWindow_referenceEdge A (by omega)
                (by omega) ha0 haw hbh⟩ M σ τ =
            regionInsertedCoeff (G := torusGraph width height) B
              (horizontalStaircaseLeftWindow ((a : ZMod width), (b : ZMod height)) L K)
              ⟨_, isRegionBoundaryEdge_horizontalStaircaseLeftWindow_referenceEdge A (by omega)
                (by omega) ha0 haw hbh⟩ N σ τ)
    (htransferBA : ∀ N : Matrix (Fin (B.bondDim
        (horizontalStaircaseReferenceEdge ((a : ZMod width), (b : ZMod height)) L K)))
        (Fin (B.bondDim
          (horizontalStaircaseReferenceEdge ((a : ZMod width), (b : ZMod height)) L K))) ℂ,
      ∃ M : Matrix (Fin (A.bondDim
          (horizontalStaircaseReferenceEdge ((a : ZMod width), (b : ZMod height)) L K)))
          (Fin (A.bondDim
            (horizontalStaircaseReferenceEdge ((a : ZMod width), (b : ZMod height)) L K))) ℂ,
        ∀ (σ : RegionPhysicalConfig (V := TorusVertex width height) (d := d)
            (horizontalStaircaseLeftWindow ((a : ZMod width), (b : ZMod height)) L K))
          (τ : RegionPhysicalConfig (V := TorusVertex width height) (d := d)
            (Finset.univ \
              horizontalStaircaseLeftWindow ((a : ZMod width), (b : ZMod height)) L K)),
          regionInsertedCoeff (G := torusGraph width height) B
              (horizontalStaircaseLeftWindow ((a : ZMod width), (b : ZMod height)) L K)
              ⟨_, isRegionBoundaryEdge_horizontalStaircaseLeftWindow_referenceEdge A (by omega)
                (by omega) ha0 haw hbh⟩ N σ τ =
            regionInsertedCoeff (G := torusGraph width height) A
              (horizontalStaircaseLeftWindow ((a : ZMod width), (b : ZMod height)) L K)
              ⟨_, isRegionBoundaryEdge_horizontalStaircaseLeftWindow_referenceEdge A (by omega)
                (by omega) ha0 haw hbh⟩ M σ τ)
    (hmul : ∀ M M' : Matrix (Fin (A.bondDim
        (horizontalStaircaseReferenceEdge ((a : ZMod width), (b : ZMod height)) L K)))
        (Fin (A.bondDim
          (horizontalStaircaseReferenceEdge ((a : ZMod width), (b : ZMod height)) L K))) ℂ,
      coeffTransferMap (G := torusGraph width height) A B
          (horizontalStaircaseLeftWindow ((a : ZMod width), (b : ZMod height)) L K)
          ⟨_, isRegionBoundaryEdge_horizontalStaircaseLeftWindow_referenceEdge A (by omega)
            (by omega) ha0 haw hbh⟩ htransferAB (M * M') =
        coeffTransferMap (G := torusGraph width height) A B
            (horizontalStaircaseLeftWindow ((a : ZMod width), (b : ZMod height)) L K)
            ⟨_, isRegionBoundaryEdge_horizontalStaircaseLeftWindow_referenceEdge A (by omega)
              (by omega) ha0 haw hbh⟩ htransferAB M *
          coeffTransferMap (G := torusGraph width height) A B
            (horizontalStaircaseLeftWindow ((a : ZMod width), (b : ZMod height)) L K)
            ⟨_, isRegionBoundaryEdge_horizontalStaircaseLeftWindow_referenceEdge A (by omega)
              (by omega) ha0 haw hbh⟩ htransferAB M') :
    ∃ (Z Zref : GL (Fin (B.bondDim
        (horizontalStaircaseReferenceEdge ((a : ZMod width), (b : ZMod height)) L K))) ℂ)
      (hE : A.bondDim
          (horizontalStaircaseReferenceEdge ((a : ZMod width), (b : ZMod height)) L K) =
        B.bondDim (horizontalStaircaseReferenceEdge ((a : ZMod width), (b : ZMod height)) L K)),
      Nonempty (EdgeCoeffIdentityWitness A B
        (horizontalStaircaseReferenceEdge ((a : ZMod width), (b : ZMod height)) L K)
        Z Zref hE) := by
  -- The window's region injectivity for `A` and `B`, from the arc-window hypotheses.
  have hRA : RegionBlockedTensorInjective (G := torusGraph width height) A
      (horizontalStaircaseLeftWindow ((a : ZMod width), (b : ZMod height)) L K) :=
    hA.horizontalStaircaseLeftWindow_injective ((a : ZMod width), (b : ZMod height))
  have hRB : RegionBlockedTensorInjective (G := torusGraph width height) B
      (horizontalStaircaseLeftWindow ((a : ZMod width), (b : ZMod height)) L K) :=
    hB.horizontalStaircaseLeftWindow_injective ((a : ZMod width), (b : ZMod height))
  -- The gauge, the bond-dimension equality, and the conjugation coefficient identity from the
  -- coefficient transfer; the host injectivity is the single-window complement at the minimal size.
  obtain ⟨hE, Z, hid⟩ := exists_windowConjCoeffIdentity_of_coeffTransfer (by omega) (by omega)
    ha0 haw hbh hRA (hA.regionBlockedTensorInjective_windowComplement hposA
      (by omega) (by omega) hxw hyh _)
    hRB (hB.regionBlockedTensorInjective_windowComplement hposB (by omega) (by omega) hxw hyh _)
    hAB hposA hposB hDim htransferAB htransferBA hmul
  refine ⟨Z, Z, hE, ⟨windowEdgeCoeffIdentityWitness_of_hypotheses hB
      (by omega) (by omega) ha0 haw hbh
    hxw hyh Z hE hposB ?_⟩⟩
  intro M σ τ
  exact hid M σ τ

/-- **The window-region witness from a region-insertion transfer datum.**

The single-datum form of `exists_windowEdgeCoeffIdentityWitness_of_coeffTransfer`: from a
`RegionInsertionTransfer` datum on the left end window at the reference edge `e`, with the
arc-window injectivity hypotheses for both tensors and the size hypotheses, the
reference edge carries an `EdgeCoeffIdentityWitness` whose per-edge and reference gauges are both
the gauge read off the transfer.  The conjugation identity is
`exists_regionConjCoeffIdentity_of_transfer`; the host injectivity is the single-window complement
at the minimal size.

The transfer datum is the structured form of the staircase route's coefficient-transfer obligation;
`regionInsertionTransfer_of_realizes` builds it from one window physical-to-virtual realization in
each direction.

Source: arXiv:1804.04964, Section 3, proof of Theorem 3, lines 1449--1572 of
`Papers/1804.04964/paper_normal.tex`; the corollary at lines 2297--2318;
`docs/paper-gaps/peps_normal_ft_2d_overlap.tex`, §5.1--5.2. -/
theorem exists_windowEdgeCoeffIdentityWitness_of_transfer
    {A B : Tensor (torusGraph width height) d} {L K a b : ℕ}
    (hA : NormalTorusArcWindowInjectivityHypotheses L K
      (regionInjectivityDataOf (G := torusGraph width height) A))
    (hB : NormalTorusArcWindowInjectivityHypotheses L K
      (regionInjectivityDataOf (G := torusGraph width height) B))
    (hL : 2 ≤ L) (hK : 2 ≤ K) (ha0 : 1 ≤ a)
    (haw : a + 2 * L ≤ width) (hbh : b + 2 * K - 1 ≤ height)
    (hxw : 2 * L + 1 ≤ width) (hyh : 2 * K + 1 ≤ height)
    (hposA : ∀ g : Edge (torusGraph width height), 0 < A.bondDim g)
    (hposB : ∀ g : Edge (torusGraph width height), 0 < B.bondDim g)
    (T : RegionInsertionTransfer (G := torusGraph width height) A B
      (horizontalStaircaseLeftWindow ((a : ZMod width), (b : ZMod height)) L K)
      ⟨_, isRegionBoundaryEdge_horizontalStaircaseLeftWindow_referenceEdge A (by omega) (by omega)
        ha0 haw hbh⟩) :
    ∃ (Z Zref : GL (Fin (B.bondDim
        (horizontalStaircaseReferenceEdge ((a : ZMod width), (b : ZMod height)) L K))) ℂ)
      (hE : A.bondDim
          (horizontalStaircaseReferenceEdge ((a : ZMod width), (b : ZMod height)) L K) =
        B.bondDim (horizontalStaircaseReferenceEdge ((a : ZMod width), (b : ZMod height)) L K)),
      Nonempty (EdgeCoeffIdentityWitness A B
        (horizontalStaircaseReferenceEdge ((a : ZMod width), (b : ZMod height)) L K)
        Z Zref hE) := by
  -- The window's region injectivity for `A` and `B`, from the arc-window hypotheses.
  have hRA : RegionBlockedTensorInjective (G := torusGraph width height) A
      (horizontalStaircaseLeftWindow ((a : ZMod width), (b : ZMod height)) L K) :=
    hA.horizontalStaircaseLeftWindow_injective ((a : ZMod width), (b : ZMod height))
  have hRB : RegionBlockedTensorInjective (G := torusGraph width height) B
      (horizontalStaircaseLeftWindow ((a : ZMod width), (b : ZMod height)) L K) :=
    hB.horizontalStaircaseLeftWindow_injective ((a : ZMod width), (b : ZMod height))
  -- The gauge and the conjugation coefficient identity from the transfer datum; the host
  -- injectivity is the single-window complement at the minimal size.
  obtain ⟨hE, Z, hid⟩ := exists_regionConjCoeffIdentity_of_transfer A B
    (horizontalStaircaseLeftWindow ((a : ZMod width), (b : ZMod height)) L K)
    ⟨_, isRegionBoundaryEdge_horizontalStaircaseLeftWindow_referenceEdge A (by omega) (by omega)
      ha0 haw hbh⟩ T hRA (hA.regionBlockedTensorInjective_windowComplement hposA
      (by omega) (by omega) hxw hyh _)
    hRB (hB.regionBlockedTensorInjective_windowComplement hposB
      (by omega) (by omega) hxw hyh _) hposA hposB
  refine ⟨Z, Z, hE, ⟨windowEdgeCoeffIdentityWitness_of_hypotheses hB
      (by omega) (by omega) ha0 haw hbh
    hxw hyh Z hE hposB ?_⟩⟩
  intro M σ τ
  exact hid M σ τ

end PEPS

end ConjugationCoefficient

section RealizationWitness

/-!
## A conditional window-region witness from single-vertex realization

The two-dimensional strengthening of the normal PEPS Fundamental Theorem
(arXiv:1804.04964, the corollary at lines 2297--2318 of `Papers/1804.04964/paper_normal.tex`) feeds
the window-region witness `windowEdgeCoeffIdentityWitness` a single-bond conjugation coefficient
identity on the reference edge `e`.  The reduction
`exists_windowEdgeCoeffIdentityWitness_of_coeffTransfer` produces the witness
from three separate inputs: the two cross-tensor coefficient transfers `htransferAB`/`htransferBA`
and the forward-transfer multiplicativity `hmul`.  This section collapses all three of those inputs
to a single block of data --- the region physical-to-virtual realization on the left end window, in
each direction.  This is a useful conditional implication.  Its single-vertex hypotheses are
stronger than normality and are not part of the source-faithful overlapping-window route.

### The injectivity engine is available from window and host injectivity

The window-level edge-insertion injectivity `windowRegionInsertedCoeff_injective` is the concrete
instance of the unconditional region injectivity `regionInsertedCoeff_injective`
(`TNLean/PEPS/FundamentalTheorem/Normal/RegionInsertion/InsertionAlgebra.lean`) at the left end
window: two matrices on the reference edge `e` giving the same region-inserted coefficient at every
window/host physical configuration are equal.  It is discharged from exactly the window's region
injectivity (`horizontalStaircaseLeftWindow_injective`) and the single-window host injectivity
(`regionBlockedTensorInjective_windowComplement`), both available at the corollary's minimal size,
with no single-vertex spanning.  This is the affirmative half of the boundary: window and host
injectivity *do* power the read-off side --- the inserted matrix is determined by its window
coefficient.

### Multiplicativity supplied by the conditional realization

What window and host injectivity do *not* supply is the multiplicativity `hmul`.  The forward
transfer of a product `M * M'` on the reference edge is a single matrix product on the bond; reading
it as the product of the two transferred matrices is the homomorphism the source takes from the
physical realization of the inserted operator.  That realization is the region physical-to-virtual
pullback `RegionTransferRealizes` at `e`'s in-region endpoint, which couples the inserted matrix to
the recovered matrix through the single-vertex spanning at that endpoint --- absent for a normal
(region-injective, not vertex-injective) tensor.  The bond product does not decompose at the window
level: there is no internal sum over an intermediate bond configuration to split `M * M'` into a
composition of two separate insertions, so the injectivity engine, although it reduces `hmul` to a
coefficient identity, cannot produce that identity on its own.

`exists_windowEdgeCoeffIdentityWitness_of_realizes` takes the two-directional realization in place
of the three transfer inputs: `regionInsertionTransfer_of_realizes`
(`TNLean/PEPS/FundamentalTheorem/Normal/RegionInsertion/SpanningStep.lean`) builds the transfer
datum from it, supplying the coefficient transfers, the unital field, *and* the multiplicativity in
one step (`regionTransferMatrix_mul_of_realizes`), and the datum feeds the landed witness packaging
`exists_windowEdgeCoeffIdentityWitness_of_transfer`.  The host injectivity is the single-window
complement at the minimal size, in contrast to the rectangle red block's host, which fails there.
The paper does not require the single-vertex realization used here: its proof sketch instead
compares physical operations on the overlapping windows and recovers the fixed-edge virtual
operation by the Lemma 5 converse (`paper_normal.tex`, lines 2368--2444).

### References

* [Molnár, Garre-Rubio, Pérez-García, Schuch, Cirac, *Normal projected entangled pair states
  generating the same state*, arXiv:1804.04964](https://arxiv.org/abs/1804.04964), Section 3, Lemma
  `inj_isomorph`, lines 254--586 of `Papers/1804.04964/paper_normal.tex`, and the corollary at lines
  2297--2318; the filled-in derivation in `docs/paper-gaps/peps_normal_ft_2d_overlap.tex`;
  and the conditional single-vertex endpoint-spanning construction in
  `docs/paper-gaps/peps_normal_ft_section3_route.tex`.
-/

namespace PEPS

variable {width height d : ℕ} [NeZero width] [NeZero height]
  [Fact (1 < width)] [Fact (1 < height)]

/-! ### The window-level edge-insertion injectivity from window and host injectivity

Two matrices on the reference edge `e` giving the same region-inserted coefficient at every
window/host physical configuration are equal.  This is the left-end-window instance of the
unconditional region injectivity `regionInsertedCoeff_injective`, discharged from the window's
region injectivity and the single-window host injectivity, both available at the minimal size. -/

/-- **The window-level edge-insertion injectivity.**

If two matrices `M`, `M'` on the reference edge `e` of the left end window give the same
region-inserted coefficient at every window/host physical configuration, they are equal.  The
window's region injectivity is `horizontalStaircaseLeftWindow_injective`; its host injectivity is
the single-window complement `regionBlockedTensorInjective_windowComplement`, both at the
corollary's minimal size.  No single-vertex spanning enters: this is the concrete instance of the
unconditional region injectivity `regionInsertedCoeff_injective`
(`TNLean/PEPS/FundamentalTheorem/Normal/RegionInsertion/InsertionAlgebra.lean`), the read-off side
that window and host injectivity power.

Source: arXiv:1804.04964, Section 3, Lemma `inj_isomorph`, lines 377--457 of
`Papers/1804.04964/paper_normal.tex`; `docs/paper-gaps/peps_normal_ft_2d_overlap.tex`. -/
theorem windowRegionInsertedCoeff_injective
    {B : Tensor (torusGraph width height) d} {L K a b : ℕ}
    (hB : NormalTorusArcWindowInjectivityHypotheses L K
      (regionInjectivityDataOf (G := torusGraph width height) B))
    (hL : 2 ≤ L) (hK : 2 ≤ K) (ha0 : 1 ≤ a)
    (haw : a + 2 * L ≤ width) (hbh : b + 2 * K - 1 ≤ height)
    (hxw : 2 * L + 1 ≤ width) (hyh : 2 * K + 1 ≤ height)
    (hposB : ∀ g : Edge (torusGraph width height), 0 < B.bondDim g)
    (M M' : Matrix (Fin (B.bondDim
        (horizontalStaircaseReferenceEdge ((a : ZMod width), (b : ZMod height)) L K)))
        (Fin (B.bondDim
          (horizontalStaircaseReferenceEdge ((a : ZMod width), (b : ZMod height)) L K))) ℂ)
    (hMM' : ∀ (σ : RegionPhysicalConfig (V := TorusVertex width height) (d := d)
          (horizontalStaircaseLeftWindow ((a : ZMod width), (b : ZMod height)) L K))
        (τ : RegionPhysicalConfig (V := TorusVertex width height) (d := d)
          (Finset.univ \ horizontalStaircaseLeftWindow ((a : ZMod width), (b : ZMod height)) L K)),
        regionInsertedCoeff (G := torusGraph width height) B
            (horizontalStaircaseLeftWindow ((a : ZMod width), (b : ZMod height)) L K)
            ⟨_, isRegionBoundaryEdge_horizontalStaircaseLeftWindow_referenceEdge B (by omega)
              (by omega) ha0 haw hbh⟩ M σ τ =
          regionInsertedCoeff (G := torusGraph width height) B
            (horizontalStaircaseLeftWindow ((a : ZMod width), (b : ZMod height)) L K)
            ⟨_, isRegionBoundaryEdge_horizontalStaircaseLeftWindow_referenceEdge B (by omega)
              (by omega) ha0 haw hbh⟩ M' σ τ) :
    M = M' := by
  have hRB : RegionBlockedTensorInjective (G := torusGraph width height) B
      (horizontalStaircaseLeftWindow ((a : ZMod width), (b : ZMod height)) L K) :=
    hB.horizontalStaircaseLeftWindow_injective ((a : ZMod width), (b : ZMod height))
  exact regionInsertedCoeff_injective (G := torusGraph width height) B
    (horizontalStaircaseLeftWindow ((a : ZMod width), (b : ZMod height)) L K)
    hRB (hB.regionBlockedTensorInjective_windowComplement hposB (by omega) (by omega) hxw hyh _)
    hposB
    ⟨_, isRegionBoundaryEdge_horizontalStaircaseLeftWindow_referenceEdge B (by omega) (by omega)
      ha0 haw hbh⟩ M M' hMM'

/-! ### A conditional window witness from two-directional single-vertex realization

The region physical-to-virtual realization on the left end window, in each direction, builds the
`RegionInsertionTransfer` datum through `regionInsertionTransfer_of_realizes` --- supplying the two
coefficient transfers, the unital field, and the forward multiplicativity together --- and the
datum feeds the landed witness packaging `exists_windowEdgeCoeffIdentityWitness_of_transfer`.  This
collapses the three separate inputs of `exists_windowEdgeCoeffIdentityWitness_of_coeffTransfer`
(`htransferAB`, `htransferBA`, `hmul`) to one block of data.  It is a conditional strengthening,
not the statement that the source's staircase argument must supply. -/

/-- **The window-region witness from the single-vertex realization.**

With the arc-window injectivity hypotheses for both tensors, the size hypotheses,
matched bond dimensions, the same state, positive bonds, the single-vertex linear independence
`hvA`/`hvB` at the reference edge's in-region endpoint, and the region physical-to-virtual
realization on the left end window in each direction (`hrealAB`/`hrealBA`), the reference edge
carries an `EdgeCoeffIdentityWitness` whose per-edge and reference gauges are both the gauge read
off the transfer.

`regionInsertionTransfer_of_realizes` builds the `RegionInsertionTransfer` datum from the two
realizations --- the coefficient transfers, the unital field, and the forward multiplicativity in
one step --- and `exists_windowEdgeCoeffIdentityWitness_of_transfer` packages it into the witness.
The host injectivity is the single-window complement at the minimal size; the region injectivity is
the window injectivity from the arc-window hypotheses.  This collapses the three separate transfer
inputs to a single realization datum under the additional single-vertex hypotheses.  The
source-faithful route does not assume those hypotheses; it uses the overlapping-window converse at
lines 2368--2444, as recorded in `docs/paper-gaps/peps_normal_ft_2d_overlap.tex`.

Source: arXiv:1804.04964, Section 3, Lemma `inj_isomorph`, lines 254--586 of
`Papers/1804.04964/paper_normal.tex`; the corollary at lines 2297--2318;
`docs/paper-gaps/peps_normal_ft_2d_overlap.tex`. -/
theorem exists_windowEdgeCoeffIdentityWitness_of_realizes
    {A B : Tensor (torusGraph width height) d} {L K a b : ℕ}
    (hA : NormalTorusArcWindowInjectivityHypotheses L K
      (regionInjectivityDataOf (G := torusGraph width height) A))
    (hB : NormalTorusArcWindowInjectivityHypotheses L K
      (regionInjectivityDataOf (G := torusGraph width height) B))
    (hL : 2 ≤ L) (hK : 2 ≤ K) (ha0 : 1 ≤ a)
    (haw : a + 2 * L ≤ width) (hbh : b + 2 * K - 1 ≤ height)
    (hxw : 2 * L + 1 ≤ width) (hyh : 2 * K + 1 ≤ height)
    (hAB : SameState A B)
    (hposA : ∀ g : Edge (torusGraph width height), 0 < A.bondDim g)
    (hposB : ∀ g : Edge (torusGraph width height), 0 < B.bondDim g)
    (hDim : A.bondDim = B.bondDim)
    (hvA : LinearIndependent ℂ (A.component (regionBoundaryEdgeInVertex
      (horizontalStaircaseLeftWindow ((a : ZMod width), (b : ZMod height)) L K)
      ⟨_, isRegionBoundaryEdge_horizontalStaircaseLeftWindow_referenceEdge A (by omega) (by omega)
        ha0 haw hbh⟩)))
    (hvB : LinearIndependent ℂ (B.component (regionBoundaryEdgeInVertex
      (horizontalStaircaseLeftWindow ((a : ZMod width), (b : ZMod height)) L K)
      ⟨_, isRegionBoundaryEdge_horizontalStaircaseLeftWindow_referenceEdge A (by omega) (by omega)
        ha0 haw hbh⟩)))
    (hrealAB : RegionTransferRealizes (G := torusGraph width height) A B
      (horizontalStaircaseLeftWindow ((a : ZMod width), (b : ZMod height)) L K)
      ⟨_, isRegionBoundaryEdge_horizontalStaircaseLeftWindow_referenceEdge A (by omega) (by omega)
        ha0 haw hbh⟩ hvA hvB hposB)
    (hrealBA : RegionTransferRealizes (G := torusGraph width height) B A
      (horizontalStaircaseLeftWindow ((a : ZMod width), (b : ZMod height)) L K)
      ⟨_, isRegionBoundaryEdge_horizontalStaircaseLeftWindow_referenceEdge A (by omega) (by omega)
        ha0 haw hbh⟩ hvB hvA hposA) :
    ∃ (Z Zref : GL (Fin (B.bondDim
        (horizontalStaircaseReferenceEdge ((a : ZMod width), (b : ZMod height)) L K))) ℂ)
      (hE : A.bondDim
          (horizontalStaircaseReferenceEdge ((a : ZMod width), (b : ZMod height)) L K) =
        B.bondDim (horizontalStaircaseReferenceEdge ((a : ZMod width), (b : ZMod height)) L K)),
      Nonempty (EdgeCoeffIdentityWitness A B
        (horizontalStaircaseReferenceEdge ((a : ZMod width), (b : ZMod height)) L K)
        Z Zref hE) := by
  have hRB : RegionBlockedTensorInjective (G := torusGraph width height) B
      (horizontalStaircaseLeftWindow ((a : ZMod width), (b : ZMod height)) L K) :=
    hB.horizontalStaircaseLeftWindow_injective ((a : ZMod width), (b : ZMod height))
  exact exists_windowEdgeCoeffIdentityWitness_of_transfer hA hB hL hK ha0 haw hbh hxw hyh
    hposA hposB
    (regionInsertionTransfer_of_realizes A B
      (horizontalStaircaseLeftWindow ((a : ZMod width), (b : ZMod height)) L K)
      ⟨_, isRegionBoundaryEdge_horizontalStaircaseLeftWindow_referenceEdge A (by omega) (by omega)
        ha0 haw hbh⟩ hvA hvB hAB hRB
      (hB.regionBlockedTensorInjective_windowComplement hposB (by omega) (by omega) hxw hyh _)
      hposA hposB hDim hrealAB hrealBA)

end PEPS

end RealizationWitness

end TNLean
