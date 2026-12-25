/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.FundamentalTheorem.Normal.RegionTransferCovariance
public import TNLean.PEPS.FundamentalTheorem.Normal.RegionInsertion.AbsorbedEquality

/-!
# Translation covariance of the orientation-adapted absorbing gauge

The bare-edge absorbed equality of the normal PEPS Fundamental Theorem on the torus is realized
by the orientation-adapted absorbing gauge `absorbedBoundaryGauge` of a transported reference
witness (arXiv:1804.04964, Section 3, proof of Theorem 3, lines 1519--1544 of
`Papers/1804.04964/paper_normal.tex`).  This file records how those absorbing gauges at two
translates of one reference witness determine each other: the gauge at the farther translate is
the gauge at the nearer one carried across the bond-dimension equality, *transposed-inverted*
exactly when the connecting translation swaps the ordered endpoints of the edge
(`transportedAbsorbedGauge_translate_pair`).

The orientation flip is forced by the edge convention: an edge stores its endpoints in
increasing order, and a wraparound translation may exchange them.  The absorbing gauge reads its
branch off the membership of the *first* stored endpoint in the witness region, so an endpoint
swap toggles the branch, replacing the absorbing matrix by its transposed inverse --- the matrix
that makes the oriented endpoint gauge action (`edgeGaugeAt`) assign the same two matrices to
the same two geometric endpoints.  A family with this covariance
(`IsTranslationCovariantGaugeFamily`) is the faithful torus form of the source's *"the same
matrix on all horizontal (vertical) edges"*: one reference matrix, transported to every edge of
the class with the orientation of the edge convention accounted for.

## References

* [Molnár, Garre-Rubio, Pérez-García, Schuch, Cirac, *Normal projected entangled pair states
  generating the same state*, arXiv:1804.04964, Section 3, proof of Theorem 3, lines 1449--1544
  of `Papers/1804.04964/paper_normal.tex`](https://arxiv.org/abs/1804.04964)
-/

@[expose] public section

open ManyBody (Edge)

open scoped BigOperators Matrix

namespace TNLean
namespace PEPS

variable {width height d : ℕ} [NeZero width] [NeZero height]
  [Fact (1 < width)] [Fact (1 < height)]

/-! ### Transport of an invertible matrix across a reflexive index equality -/

/-- Transport of an invertible matrix across a reflexive index-size equality is the identity. -/
theorem glReindex_self {m : ℕ} (h : m = m) (Z : GL (Fin m) ℂ) :
    glReindex h Z = Z := by
  ext : 1
  rw [glReindex_coe]
  simp

/-- Packaged transposition commutes with index transport. -/
theorem glTranspose_glReindex {m n : ℕ} (h : m = n) (Z : GL (Fin m) ℂ) :
    glTranspose (glReindex h Z) = glReindex h (glTranspose Z) := by
  ext : 1
  rw [glTranspose_coe, glReindex_coe, glReindex_coe, glTranspose_coe]
  exact Matrix.transpose_reindex _ _ _

/-- The inverse of the packaged transpose is the packaged transpose of the inverse. -/
theorem glTranspose_inv {m : ℕ} (Z : GL (Fin m) ℂ) :
    (glTranspose Z)⁻¹ = glTranspose Z⁻¹ := by
  ext : 1
  rw [glTranspose_inv_coe, glTranspose_coe]

/-- Packaged transposition is an involution. -/
theorem glTranspose_glTranspose {m : ℕ} (Z : GL (Fin m) ℂ) :
    glTranspose (glTranspose Z) = Z := by
  ext : 1
  rw [glTranspose_coe, glTranspose_coe, Matrix.transpose_transpose]

/-! ### Composition of torus translations on edges -/

/-- The edge action of two successive torus translations is the edge action of their composite
translation: pushing an edge through `(a, b)` and then `(c, g)` lands on its `(a + c, b + g)`
translate. -/
theorem translateEdge_translateEdge (a c : ZMod width) (b g : ZMod height)
    (e : Edge (torusGraph width height)) :
    ManyBody.Edge.map (translate c g) (ManyBody.Edge.map (translate a b) e) =
      ManyBody.Edge.map (translate (a + c) (b + g)) e := by
  apply ManyBody.Edge.ofAdj_eq_of_endpoints
  rcases ManyBody.Edge.map_endpoints (translate (a + c) (b + g)) e with ⟨o1, o2⟩ | ⟨o1, o2⟩ <;>
    rcases ManyBody.Edge.map_endpoints (translate a b) e with ⟨p1, p2⟩ | ⟨p1, p2⟩
  · exact Or.inl ⟨by rw [p1, o1]; apply Prod.ext <;> simp <;> ring,
      by rw [p2, o2]; apply Prod.ext <;> simp <;> ring⟩
  · exact Or.inr ⟨by rw [p1, o2]; apply Prod.ext <;> simp <;> ring,
      by rw [p2, o1]; apply Prod.ext <;> simp <;> ring⟩
  · exact Or.inr ⟨by rw [p1, o2]; apply Prod.ext <;> simp <;> ring,
      by rw [p2, o1]; apply Prod.ext <;> simp <;> ring⟩
  · exact Or.inl ⟨by rw [p1, o1]; apply Prod.ext <;> simp <;> ring,
      by rw [p2, o2]; apply Prod.ext <;> simp <;> ring⟩

/-! ### Rigidity of the translation parameter on an orientation class

For widths and heights above two, a right (up) edge determines its left (lower) endpoint, so the
translation carrying one fixed reference edge to a given edge of its orientation class is unique.
This is the bookkeeping that identifies the per-edge choice of translation made by the gauge
family with any other translation reaching the same edge. -/

/-- For `2 < width`, the translation carrying a right edge to a given edge is unique. -/
theorem translate_param_unique_right (hw : 2 < width) (p : TorusVertex width height)
    {a a' : ZMod width} {b b' : ZMod height}
    (h : ManyBody.Edge.map (translate a b) (torusRightEdge p) =
      ManyBody.Edge.map (translate a' b') (torusRightEdge p)) :
    a = a' ∧ b = b' := by
  rw [← translateEdge_eq_map, ← translateEdge_eq_map, translateEdge_torusRightEdge,
    translateEdge_torusRightEdge] at h
  have : Fact (2 < width) := ⟨hw⟩
  have := torusRightEdge_injective h
  exact ⟨add_left_cancel (congrArg Prod.fst this), add_left_cancel (congrArg Prod.snd this)⟩

/-- For `2 < height`, the translation carrying an up edge to a given edge is unique. -/
theorem translate_param_unique_up (hh : 2 < height) (p : TorusVertex width height)
    {a a' : ZMod width} {b b' : ZMod height}
    (h : ManyBody.Edge.map (translate a b) (torusUpEdge p) =
      ManyBody.Edge.map (translate a' b') (torusUpEdge p)) :
    a = a' ∧ b = b' := by
  rw [← translateEdge_eq_map, ← translateEdge_eq_map, translateEdge_torusUpEdge,
    translateEdge_torusUpEdge] at h
  have : Fact (2 < height) := ⟨hh⟩
  have := torusUpEdge_injective h
  exact ⟨add_left_cancel (congrArg Prod.fst this), add_left_cancel (congrArg Prod.snd this)⟩

/-! ### The endpoint geometry of a translated boundary edge -/

/-- The first stored endpoint of a translated boundary edge is the translate of one of the two
stored endpoints of the original edge. -/
theorem boundaryEdgeMap_translate_fst_or
    (R : Finset (TorusVertex width height))
    (f : {f : Edge (torusGraph width height) //
      ManyBody.IsRegionBoundaryEdge (G := torusGraph width height) R f})
    (a : ZMod width) (b : ZMod height) :
    (boundaryEdgeMap (translate a b) R f).val.val.1 = translate a b f.val.val.1 ∨
      (boundaryEdgeMap (translate a b) R f).val.val.1 = translate a b f.val.val.2 := by
  rw [boundaryEdgeMap_coe]
  rcases ManyBody.Edge.map_endpoints (translate a b) f.val with ⟨h1, _⟩ | ⟨h1, _⟩
  · exact Or.inl h1
  · exact Or.inr h1

/-- **Membership reads orientation.**  For a boundary edge whose first stored endpoint lies in
the region, the first stored endpoint of any translate of the edge lies in the translated region
exactly when the translation preserved the stored endpoint order. -/
theorem boundaryEdgeMap_translate_fst_mem_iff
    (R : Finset (TorusVertex width height))
    (f : {f : Edge (torusGraph width height) //
      ManyBody.IsRegionBoundaryEdge (G := torusGraph width height) R f})
    (hmem : f.val.val.1 ∈ R) (a : ZMod width) (b : ZMod height) :
    (boundaryEdgeMap (translate a b) R f).val.val.1 ∈ Region.map (translate a b) R ↔
      (boundaryEdgeMap (translate a b) R f).val.val.1 = translate a b f.val.val.1 := by
  have hne : f.val.val.1 ≠ f.val.val.2 := ne_of_lt f.val.property.1
  rcases boundaryEdgeMap_translate_fst_or R f a b with h | h
  · rw [h]
    simp only [mem_Region_map_apply, hmem]
  · rw [h]
    constructor
    · intro hmem2
      rw [mem_Region_map_apply] at hmem2
      exact absurd hmem2 (boundary_right_not_mem R f.property hmem)
    · intro heq
      exact absurd ((translate a b).toEquiv.injective heq).symm hne

/-! ### The transported absorbing gauge and its translation covariance -/

/-- The orientation-adapted absorbing gauge of the `(a, b)`-translate of a reference witness:
the absorbing gauge (`absorbedBoundaryGauge`) of the translated region at the translated
boundary edge, applied to the reference gauge `Z` carried across the bond-dimension equality of
the translation-invariant second tensor.

Source: arXiv:1804.04964, Section 3, proof of Theorem 3, lines 1519--1544 of
`Papers/1804.04964/paper_normal.tex`. -/
noncomputable def transportedAbsorbedGauge (B : Tensor (torusGraph width height) d)
    (hB : IsTorusTranslationInvariant B)
    (R : Finset (TorusVertex width height))
    (f : {f : Edge (torusGraph width height) //
      ManyBody.IsRegionBoundaryEdge (G := torusGraph width height) R f})
    (Z : GL (Fin (B.bondDim f.val)) ℂ) (a : ZMod width) (b : ZMod height) :
    GL (Fin (B.bondDim (boundaryEdgeMap (translate a b) R f).val)) ℂ :=
  absorbedBoundaryGauge (G := torusGraph width height) B (Region.map (translate a b) R)
    (boundaryEdgeMap (translate a b) R f)
    (glReindex (bondDim_boundaryEdgeMap_translate hB a b R f).symm Z)

/-- The reference gauge transported to the `(a', b')`-translate is the reference gauge
transported to the `(a, b)`-translate carried across the bond-dimension equality between the two
translated edges. -/
theorem glReindex_glReindex_bondDim
    {B : Tensor (torusGraph width height) d} (hB : IsTorusTranslationInvariant B)
    (R : Finset (TorusVertex width height))
    (f : {f : Edge (torusGraph width height) //
      ManyBody.IsRegionBoundaryEdge (G := torusGraph width height) R f})
    (Z : GL (Fin (B.bondDim f.val)) ℂ) (a a' : ZMod width) (b b' : ZMod height)
    (h : B.bondDim (boundaryEdgeMap (translate a b) R f).val =
      B.bondDim (boundaryEdgeMap (translate a' b') R f).val) :
    glReindex (bondDim_boundaryEdgeMap_translate hB a' b' R f).symm Z =
      glReindex h (glReindex (bondDim_boundaryEdgeMap_translate hB a b R f).symm Z) := by
  rw [glReindex_glReindex]

/-- **Translation covariance of the transported absorbing gauge.**

The absorbing gauges of two translates of one reference witness determine each other: if the
translation `(c, g)` carries the `(a, b)`-translate of the reference boundary edge onto the
`(a', b')`-translate pointwise on the two stored endpoints, then the absorbing gauge at
`(a', b')` is the absorbing gauge at `(a, b)` carried across the bond-dimension equality when
the stored endpoint order is preserved, and its transposed inverse when the order is swapped.

This is the faithful torus form of the source's single horizontal (vertical) matrix: one
reference gauge, transported to every translate, with the wraparound endpoint swap of the edge
convention accounted for by the transposed inverse.

Source: arXiv:1804.04964, Section 3, proof of Theorem 3, lines 1449--1544 of
`Papers/1804.04964/paper_normal.tex`. -/
theorem transportedAbsorbedGauge_translate_pair
    (B : Tensor (torusGraph width height) d) (hB : IsTorusTranslationInvariant B)
    (R : Finset (TorusVertex width height))
    (f : {f : Edge (torusGraph width height) //
      ManyBody.IsRegionBoundaryEdge (G := torusGraph width height) R f})
    (Z : GL (Fin (B.bondDim f.val)) ℂ) (hmem : f.val.val.1 ∈ R)
    (a a' c : ZMod width) (b b' g : ZMod height)
    (hsu : translate c g (translate a b f.val.val.1) = translate a' b' f.val.val.1)
    (hsv : translate c g (translate a b f.val.val.2) = translate a' b' f.val.val.2)
    (h : B.bondDim (boundaryEdgeMap (translate a b) R f).val =
      B.bondDim (boundaryEdgeMap (translate a' b') R f).val) :
    transportedAbsorbedGauge B hB R f Z a' b' =
      if (boundaryEdgeMap (translate a' b') R f).val.val.1 =
          translate c g (boundaryEdgeMap (translate a b) R f).val.val.1 then
        glReindex h (transportedAbsorbedGauge B hB R f Z a b)
      else
        glReindex h ((glTranspose (transportedAbsorbedGauge B hB R f Z a b))⁻¹) := by
  classical
  have hne : f.val.val.1 ≠ f.val.val.2 := ne_of_lt f.val.property.1
  -- Abbreviate the two transported reference gauges.
  set Zs := glReindex (bondDim_boundaryEdgeMap_translate hB a b R f).symm Z with hZs
  set Zs' := glReindex (bondDim_boundaryEdgeMap_translate hB a' b' R f).symm Z with hZs'
  have hZrel : Zs' = glReindex h Zs := by
    rw [hZs, hZs']
    exact glReindex_glReindex_bondDim hB R f Z a a' b b' h
  -- The two orientation conditions.
  have hPiff := boundaryEdgeMap_translate_fst_mem_iff R f hmem a b
  have hPiff' := boundaryEdgeMap_translate_fst_mem_iff R f hmem a' b'
  rw [transportedAbsorbedGauge, transportedAbsorbedGauge, absorbedBoundaryGauge,
    absorbedBoundaryGauge, ← hZs, ← hZs']
  by_cases hP : (boundaryEdgeMap (translate a b) R f).val.val.1 ∈ Region.map (translate a b) R <;>
    by_cases hP' :
      (boundaryEdgeMap (translate a' b') R f).val.val.1 ∈ Region.map (translate a' b') R
  · -- Both orders preserved: the connecting translation preserves the order.
    have hQ : (boundaryEdgeMap (translate a' b') R f).val.val.1 =
        translate c g (boundaryEdgeMap (translate a b) R f).val.val.1 := by
      rw [hPiff'.mp hP', hPiff.mp hP, hsu]
    rw [ite_eq_left hP, ite_eq_left hP', ite_eq_left hQ, hZrel, glTranspose_glReindex]
  · -- Order preserved at `(a, b)`, swapped at `(a', b')`: the connecting translation swaps.
    have hQ : ¬((boundaryEdgeMap (translate a' b') R f).val.val.1 =
        translate c g (boundaryEdgeMap (translate a b) R f).val.val.1) := by
      have hfst' : (boundaryEdgeMap (translate a' b') R f).val.val.1 =
          translate a' b' f.val.val.2 :=
        (boundaryEdgeMap_translate_fst_or R f a' b').resolve_left (fun hcon => hP' (by
          rw [hPiff']; exact hcon))
      rw [hfst', hPiff.mp hP, hsu]
      intro hcon
      exact hne ((translate a' b').toEquiv.injective hcon).symm
    rw [ite_eq_left hP, ite_eq_right hP', ite_eq_right hQ, hZrel, ← map_inv,
      glTranspose_glTranspose]
  · -- Order swapped at `(a, b)`, preserved at `(a', b')`: the connecting translation swaps.
    have hQ : ¬((boundaryEdgeMap (translate a' b') R f).val.val.1 =
        translate c g (boundaryEdgeMap (translate a b) R f).val.val.1) := by
      have hfst : (boundaryEdgeMap (translate a b) R f).val.val.1 = translate a b f.val.val.2 :=
        (boundaryEdgeMap_translate_fst_or R f a b).resolve_left (fun hcon => hP (by
          rw [hPiff]; exact hcon))
      rw [hfst, hPiff'.mp hP', hsv]
      intro hcon
      exact hne ((translate a' b').toEquiv.injective hcon)
    rw [ite_eq_right hP, ite_eq_left hP', ite_eq_right hQ, hZrel,
      glTranspose_glReindex, glTranspose_inv,
      inv_inv]
  · -- Both orders swapped: the connecting translation preserves the order.
    have hQ : (boundaryEdgeMap (translate a' b') R f).val.val.1 =
        translate c g (boundaryEdgeMap (translate a b) R f).val.val.1 := by
      have hfst : (boundaryEdgeMap (translate a b) R f).val.val.1 = translate a b f.val.val.2 :=
        (boundaryEdgeMap_translate_fst_or R f a b).resolve_left (fun hcon => hP (by
          rw [hPiff]; exact hcon))
      have hfst' : (boundaryEdgeMap (translate a' b') R f).val.val.1 =
          translate a' b' f.val.val.2 :=
        (boundaryEdgeMap_translate_fst_or R f a' b').resolve_left (fun hcon => hP' (by
          rw [hPiff']; exact hcon))
      rw [hfst, hfst', hsv]
    rw [ite_eq_right hP, ite_eq_right hP', ite_eq_left hQ, hZrel, ← map_inv]

/-! ### Translation-covariant gauge families -/

/-- A per-edge gauge family over the bonds of a translation-invariant tensor is **translation
covariant** when the gauge at any translate of an edge is the gauge at the edge carried across
the bond-dimension equality, transposed-inverted exactly when the translation swaps the stored
endpoint order.  This is the faithful torus form of the source's *"the same matrix `X` (`Y`) on
all horizontal (vertical) edges"*, with the wraparound endpoint swap of the ordered edge
convention accounted for.

Source: arXiv:1804.04964, Section 3, proof of Theorem 3, line 1498 of
`Papers/1804.04964/paper_normal.tex`. -/
def IsTranslationCovariantGaugeFamily (B : Tensor (torusGraph width height) d)
    (X : (e : Edge (torusGraph width height)) → GL (Fin (B.bondDim e)) ℂ) : Prop :=
  ∀ (a : ZMod width) (b : ZMod height) (e : Edge (torusGraph width height))
    (h : B.bondDim e = B.bondDim (ManyBody.Edge.map (translate a b) e)),
    X (ManyBody.Edge.map (translate a b) e) =
      if (ManyBody.Edge.map (translate a b) e).val.1 = translate a b e.val.1 then glReindex h (X e)
      else glReindex h ((glTranspose (X e))⁻¹)

end PEPS
end TNLean
