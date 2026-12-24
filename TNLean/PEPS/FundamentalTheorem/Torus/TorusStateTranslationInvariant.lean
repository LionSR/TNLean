/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Basic.Complex.Basic
public import TNLean.PEPS.FundamentalTheorem.ConnectedGraph.InjectiveFundamentalTheorem
public import TNLean.PEPS.Tensor.Torus.TorusTranslationInvariant

/-!
# Translation-invariant torus states have orientation-uniform bond dimensions

The Applications section of arXiv:1804.04964 considers a possibly site-dependent
injective PEPS whose represented state, rather than its tensor family, is
translation invariant.  Its two-dimensional corollary first concludes that all
horizontal bond dimensions agree and all vertical bond dimensions agree.

This file proves exactly that first conclusion.  Translation invariance of the
state identifies the tensor with each translated transport at the level of state
coefficients.  Injectivity (`Tensor.IsInjective`, which includes the source's
convention that virtual bond spaces are nonzero) is preserved by transport, so the
virtual-operation algebra isomorphism from the proof of the injective PEPS
Fundamental Theorem forces equality of the corresponding bond dimensions.
Transitivity of torus translations on each orientation class then gives one
horizontal and one vertical dimension.

The repeated injective tensor representing the same state is constructed in
`TNLean.PEPS.FundamentalTheorem.Torus.TorusCommonTensor` when both torus periods are at least three,
as in the source's simple square lattice. The derivation is recorded in
`docs/paper-gaps/peps_normal_ft_section3_route.tex`.

## Reference

* [Molnár, Garre-Rubio, Pérez-García, Schuch, Cirac, *Normal projected
  entangled pair states generating the same state*, arXiv:1804.04964,
  Applications section, lines 1801 and 1891--1894 of
  `Papers/1804.04964/paper_normal.tex`](https://arxiv.org/abs/1804.04964).
-/

@[expose] public section

open ManyBody (Edge)

namespace TNLean
namespace PEPS

variable {width height d : ℕ} [NeZero width] [NeZero height]
  [Fact (1 < width)] [Fact (1 < height)]

/-- A torus PEPS represents a translation-invariant state when every state
coefficient is unchanged after precomposition of the physical configuration
with a torus translation.

This is weaker than `IsTorusTranslationInvariant A`: the local tensor family
may depend on the site even though its contracted state is translation
invariant.

Source: arXiv:1804.04964, Applications section, lines 1801 and 1891--1894 of
`Papers/1804.04964/paper_normal.tex`. -/
def IsTorusTranslationInvariantState
    (A : Tensor (torusGraph width height) d) : Prop :=
  ∀ (a : ZMod width) (b : ZMod height)
    (σ : TorusVertex width height → Fin d),
    stateCoeff A (fun v ↦ σ (translate a b v)) = stateCoeff A σ

/-- A translation-invariant torus tensor represents a translation-invariant
state.

Source: arXiv:1804.04964, Applications section, lines 1801 and 1891--1894 of
`Papers/1804.04964/paper_normal.tex`. -/
theorem IsTorusTranslationInvariant.isTorusTranslationInvariantState
    {A : Tensor (torusGraph width height) d}
    (hA : IsTorusTranslationInvariant A) :
    IsTorusTranslationInvariantState A :=
  fun a b σ ↦ stateCoeff_translationInvariant hA a b σ

/-- State translation invariance identifies a tensor with its transported
translate at the level of all state coefficients.

Source: arXiv:1804.04964, Applications section, lines 1801 and 1891--1894 of
`Papers/1804.04964/paper_normal.tex`. -/
theorem sameState_transport_of_isTorusTranslationInvariantState
    {A : Tensor (torusGraph width height) d}
    (hA : IsTorusTranslationInvariantState A)
    (a : ZMod width) (b : ZMod height) :
    SameState A (A.transport (translate a b)) := by
  intro σ
  rw [stateCoeff_transport]
  exact (hA a b σ).symm

/-- For an injective PEPS, translation invariance
of the represented state forces the bond dimension at every translated edge
to equal the original bond dimension.

The proof uses only the virtual-operation algebra isomorphism from the proof of
the injective PEPS Fundamental Theorem.  It does not require a choice of gauge
or a connectivity argument.

Source: arXiv:1804.04964, Applications section, lines 1801 and 1891--1894 of
`Papers/1804.04964/paper_normal.tex`. -/
theorem bondDim_translateEdge_of_isTorusTranslationInvariantState
    {A : Tensor (torusGraph width height) d}
    (hInj : A.IsInjective)
    (hTI : IsTorusTranslationInvariantState A)
    (a : ZMod width) (b : ZMod height)
    (e : Edge (torusGraph width height)) :
    A.bondDim (translateEdge a b e) = A.bondDim e := by
  let φ := translate a b
  have hDim : A.bondDim = (A.transport φ).bondDim :=
    bondDim_eq_of_isInjective_sameState A (A.transport φ) hInj (hInj.transport φ)
      (sameState_transport_of_isTorusTranslationInvariantState hTI a b)
  rw [translateEdge_eq_map]
  have h := congrFun hDim (ManyBody.Edge.map φ e)
  simpa only [Tensor.transport_bondDim, ManyBody.Edge.map_symm_map] using h

/-- The horizontal bond dimension of an injective translation-invariant state
is independent of the left endpoint of the edge.

Source: arXiv:1804.04964, Applications section, lines 1801 and 1891--1894 of
`Papers/1804.04964/paper_normal.tex`. -/
theorem bondDim_torusRightEdge_const_of_isTorusTranslationInvariantState
    {A : Tensor (torusGraph width height) d}
    (hInj : A.IsInjective)
    (hTI : IsTorusTranslationInvariantState A)
    (p p' : TorusVertex width height) :
    A.bondDim (torusRightEdge p') = A.bondDim (torusRightEdge p) :=
  bondDim_torusRightEdge_const_of_translate A.bondDim
    (bondDim_translateEdge_of_isTorusTranslationInvariantState hInj hTI)
    p p'

/-- The vertical bond dimension of an injective translation-invariant state is
independent of the lower endpoint of the edge.

Source: arXiv:1804.04964, Applications section, lines 1801 and 1891--1894 of
`Papers/1804.04964/paper_normal.tex`. -/
theorem bondDim_torusUpEdge_const_of_isTorusTranslationInvariantState
    {A : Tensor (torusGraph width height) d}
    (hInj : A.IsInjective)
    (hTI : IsTorusTranslationInvariantState A)
    (p p' : TorusVertex width height) :
    A.bondDim (torusUpEdge p') = A.bondDim (torusUpEdge p) :=
  bondDim_torusUpEdge_const_of_translate A.bondDim
    (bondDim_translateEdge_of_isTorusTranslationInvariantState hInj hTI)
    p p'

/-- **An injective PEPS representing a translation-invariant state has
orientation-uniform bond dimensions.**

All horizontal bond dimensions equal the dimension at the reference right
edge, and all vertical bond dimensions equal the dimension at the reference up
edge.  This is the first conclusion of the two-dimensional
Applications-section corollary.

Source: arXiv:1804.04964, Applications section, lines 1801 and 1891--1894 of
`Papers/1804.04964/paper_normal.tex`. -/
theorem torusUniformBondDim_of_isTorusTranslationInvariantState
    {A : Tensor (torusGraph width height) d}
    (hInj : A.IsInjective)
    (hTI : IsTorusTranslationInvariantState A) :
    TorusUniformBondDim A.bondDim
      (A.bondDim (torusRightEdge 0)) (A.bondDim (torusUpEdge 0)) :=
  torusUniformBondDim_of_translate A.bondDim
    (bondDim_translateEdge_of_isTorusTranslationInvariantState hInj hTI)

end PEPS
end TNLean
