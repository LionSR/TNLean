/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Graph.Torus.TorusLatticeGraph
public import TNLean.PEPS.FundamentalTheorem.Injective.GaugeAction
public import TNLean.PEPS.Tensor.Region.RegionBlock
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import TNLean.PEPS.FundamentalTheorem.Normal.RegionInsertion.BlockRangeCoincidence

/-!
# The scalar condition of the normal PEPS Fundamental Theorem on the discrete torus

This file proves the scalar condition of the translationally invariant normal
PEPS Fundamental Theorem on the discrete torus (arXiv:1804.04964, Section 4,
Theorem 3, lines 1453--1471 of `Papers/1804.04964/paper_normal.tex`): if a single
scalar `λ` relates `A` to the gauge action of the second tensor at every torus
vertex, then `λ^{width·height} = 1`.

The per-vertex relation `A_v = λ · gaugeVertex B Z v` is the output of the `R`/`S`
region comparison (`RegionComplementComparison.regionComplement_comparison`); the
two layers here take it, or the comparison data producing it, as a hypothesis and
discharge the scalar condition on top.  The nonvanishing state coefficient needed
for the scalar cancellation is supplied by region injectivity of a single
comparison region and its complement
(`prod_perVertexScalar_eq_one_of_regionInjective`), so no vertex injectivity of `A`
is assumed: only injectivity after blocking, as the source requires.  The
theorem which uses it is `fundamentalTheorem_normalTorusArcWindowPEPS`.

## References

* [Molnár, Garre-Rubio, Pérez-García, Schuch, Cirac, *Normal projected entangled
  pair states generating the same state*, arXiv:1804.04964, Section 4, Theorem 3,
  lines 1449--1471 of
  `Papers/1804.04964/paper_normal.tex`](https://arxiv.org/abs/1804.04964)
-/

@[expose] public section

open ManyBody (Edge)

open scoped BigOperators Matrix

namespace TNLean
namespace PEPS

variable {width height d : ℕ} [NeZero width] [NeZero height]

/-! ### The number of torus sites -/

/-- The number of vertices of the discrete `width × height` torus is
`width · height`. -/
theorem card_torusVertex (width height : ℕ) [NeZero width] [NeZero height] :
    Fintype.card (TorusVertex width height) = width * height := by
  simp [TorusVertex, Fintype.card_prod, ZMod.card]

/-! ### The scalar condition `λ^{width·height} = 1` on the torus -/

/-- **The scalar condition `λ^{width·height} = 1` on the torus.**

If a single scalar `λ` relates `A` to the gauge action of the second tensor at
every torus vertex (`A_v = λ · gaugeVertex B Z v`, the translationally invariant
per-vertex relation, all `c_v` equal to `λ`), then under the same state, positive
bonds, and a single comparison region `R` whose block and complement block are both
blocked-tensor injective, `λ` raised to the number of torus sites is one:
`λ^{width·height} = 1`.

This is the torus scalar condition of arXiv:1804.04964, Section 4, Theorem 3
(line 1471: `λ^{n·m} = 1`). It follows from
`prod_perVertexScalar_eq_one_of_regionInjective`: under translation invariance the
per-vertex scalars are all equal to `λ`, so their product over the `width × height`
torus is `λ^{width·height}`, and the region-injective nonvanishing state equality
forces that product to be one.

Source: arXiv:1804.04964, Section 4, Theorem 3, line 1471 of
`Papers/1804.04964/paper_normal.tex`. -/
theorem lambda_pow_card_torus_eq_one [Fact (1 < width)] [Fact (1 < height)]
    (A B : Tensor (torusGraph width height) d)
    (R : Finset (TorusVertex width height))
    (hRA : RegionBlockedTensorInjective (G := torusGraph width height) A R)
    (hCA : RegionBlockedTensorInjective (G := torusGraph width height) A
      (Finset.univ \ R))
    (hpos : ∀ e : Edge (torusGraph width height), 0 < A.bondDim e)
    (hAB : SameState A B)
    (Z : (e : Edge (torusGraph width height)) → GL (Fin (B.bondDim e)) ℂ)
    (hbd : A.bondDim = B.bondDim)
    (lam : ℂ)
    (hPV : ∀ (v : TorusVertex width height)
      (η : (ie : IncidentEdge (torusGraph width height) v) → Fin (A.bondDim ie.val))
      (σ : Fin d),
      A.component v η σ =
        lam * gaugeVertex B Z v (fun ie => Fin.cast (congr_fun hbd ie.val) (η ie)) σ) :
    lam ^ (width * height) = 1 := by
  have hprod := prod_perVertexScalar_eq_one_of_regionInjective A B R hRA hCA hpos hAB Z hbd
    (fun _ => lam) hPV
  rw [Finset.prod_const, Finset.card_univ, card_torusVertex width height] at hprod
  exact hprod

end PEPS
end TNLean
