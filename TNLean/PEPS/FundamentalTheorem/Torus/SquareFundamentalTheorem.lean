/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.FundamentalTheorem.Torus.TorusAbsorbedCovariance
public import TNLean.PEPS.FundamentalTheorem.Torus.TorusCommonTensorCoordinates
public import TNLean.PEPS.FundamentalTheorem.Torus.Window.WindowComplement
public import TNLean.PEPS.Injectivity.Normal.NormalSquareInjectivity
import TNLean.PEPS.FundamentalTheorem.Torus.TorusArcWindowFundamentalTheorem
import TNLean.PEPS.FundamentalTheorem.Normal.EdgeGaugeUniqueness
import TNLean.PEPS.Graph.Torus.TorusEdgeCoordinates

/-!
# The Fundamental Theorem for normal square-lattice PEPS with injective `2 × 3` rectangles

This file proves Theorem 3 of arXiv:1804.04964 (`Papers/1804.04964/paper_normal.tex`, lines
1449--1472) on the periodic `width × height` square lattice with `width, height ≥ 7`: two
translation-invariant normal tensors with injective `2 × 3` and `3 × 2` rectangles that generate
the same state differ by one horizontal matrix `X`, one vertical matrix `Y` and a scalar `λ` with
`λ^{n·m} = 1`, and `X` and `Y` are unique up to multiplicative constants.

The theorem is the case `L = 2`, `K = 3` of the normal translation-invariant PEPS corollary
(`exists_translationCovariantGauge_of_normalArcWindows_sameState` and
`torusGauge_unique_scalar_of_normalArcWindows`, source lines 2297--2444), which needs only
`width ≥ 5` and `height ≥ 7`. By translation invariance the injective `2 × 3` rectangle at the
origin gives an injective cyclic window at every site
(`IsNormalTorusRectanglePEPS.isNormalTorusArcWindowPEPS`).

Translation-covariant gauge families correspond to pairs `(X, Y)` (`torusEdgeGaugeOfHV`,
`eq_torusEdgeGaugeOfHV_of_isTranslationCovariant`). At every torus site, interior or seam, the
endpoint reversal of a wrapping edge cancels against `edgeGaugeAt`, which gives the uniform
four-leg action `(Y on north)(Y⁻¹ on south)(X on west)(X⁻¹ on east)`
(`gaugeVertex_torusEdgeGaugeOfHV_fourLeg`).

**Local fix (nonzero virtual spaces):** the source treats every virtual bond space as
nonzero (`Papers/1804.04964/paper_normal.tex`, lines 582 and 1037). This convention is
carried by `IsNormalTorusRectanglePEPS.bondDim_pos`. Documented in
`docs/paper-gaps/peps_injective_ft_section3_route.tex`.

## References

* [Molnár, Garre-Rubio, Pérez-García, Schuch, Cirac, *Normal projected entangled pair
  states generating the same state*, arXiv:1804.04964, Section 4, Theorem 3, lines
  1449--1572 of `Papers/1804.04964/paper_normal.tex`](https://arxiv.org/abs/1804.04964)
-/

@[expose] public section

open ManyBody (Edge)

open scoped BigOperators Matrix

namespace TNLean
namespace PEPS

section WindowInjectivity

variable {width height d : ℕ} [NeZero width] [NeZero height]
  [Fact (1 < width)] [Fact (1 < height)]

/-- If a translation-invariant tensor has injective `2 × 3` rectangles, then every cyclic
`2 × 3` window is injective, because it is a translate of the rectangle at the origin.

Source: arXiv:1804.04964, Section 3, Theorem 3, lines 1453--1454, and the corollary at lines
2297--2318 of `Papers/1804.04964/paper_normal.tex`. -/
theorem IsNormalTorusRectanglePEPS.isNormalTorusArcWindowPEPS
    {A : Tensor (torusGraph width height) d} (hAn : IsNormalTorusRectanglePEPS A)
    (hA : IsTorusTranslationInvariant A) (hw : 2 ≤ width) (hh : 3 ≤ height) :
    IsNormalTorusArcWindowPEPS 2 3 A where
  arcWindow_injective s := by
    have h := regionBlockedTensorInjective_translate hA s.1 s.2 _
      (hAn.rect23_injective (xStart := 0) (yStart := 0) (by omega) (by omega))
    rwa [← torusArcRectangle_eq_map_origin] at h
  bondDim_pos := hAn.bondDim_pos

end WindowInjectivity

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

Source: arXiv:1804.04964, Section 4, Theorem 3, lines 1451--1471 of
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

Source: arXiv:1804.04964, Section 4, proof of Theorem 3, line 1498 of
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
              B.component v η'' σ := rfl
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
        simpa [Fintype.piFinset_univ, Matrix.mul_apply] using
          (Finset.prod_univ_sum (fun ie : IncidentEdge G v => Finset.univ)
            (fun ie k => edgeGaugeAt B (fun e => (Z e)⁻¹) v ie (η ie) k *
              edgeGaugeAt B Z v ie k (η'' ie))).symm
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
    rw [hprod]; change _ * (μ * (applyGauge B Z).component v (eCast η') σ) = _; ring
  rw [hga, gaugeVertex_applyGauge_inv, ← mul_assoc, inv_mul_cancel₀ hμne, one_mul]; rfl

/-- **Fundamental Theorem for normal square-lattice PEPS (Molnár et al., Theorem 3).**

Let `A` and `B` be translationally invariant normal PEPS tensors on the periodic
`width × height` square lattice (`width, height ≥ 7`) whose `2 × 3` and `3 × 2`
rectangles are injective. If `A` and `B` generate the same state, then their bond
dimensions coincide and there exist a horizontal gauge `X`, a vertical gauge `Y`, and a
scalar `λ` with `λ^{width·height} = 1` such that `B` is obtained from `A` by acting with
`λ` and `(Y on north)(Y⁻¹ on south)(X on west)(X⁻¹ on east)` at every site.

Source: arXiv:1804.04964, Section 4, Theorem 3, lines 1451--1472 of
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
  obtain ⟨hbond, Z, μ, hZcov, hPV, hμ⟩ :=
    exists_translationCovariantGauge_of_normalArcWindows_sameState A B
      (hAn.isNormalTorusArcWindowPEPS hA (by omega) (by omega))
      (hBn.isNormalTorusArcWindowPEPS hB (by omega) (by omega)) hA hB hAB
      (by omega) (by omega) (by omega) (by omega)
  let hUB := torusUniformBondDim_of_translationInvariant hB
  let X : GL (Fin (B.bondDim (torusRightEdge 0))) ℂ := glTranspose (Z (torusRightEdge 0))
  let Y : GL (Fin (B.bondDim (torusUpEdge 0))) ℂ := (Z (torusUpEdge 0))⁻¹
  have hZeq : Z = torusEdgeGaugeOfHV B hUB X⁻¹ Y⁻¹ := by
    have hcov := eq_torusEdgeGaugeOfHV_of_isTranslationCovariant hB (by omega) (by omega) hZcov
    have hY : Z (torusUpEdge 0) = Y⁻¹ := (inv_inv _).symm
    rwa [hY] at hcov
  let XA := glReindex (congr_fun hbond (torusRightEdge 0)).symm X
  let YA := glReindex (congr_fun hbond (torusUpEdge 0)).symm Y
  have hZinv : (fun e => glReindex (congr_fun hbond e).symm (Z e)⁻¹) =
      torusEdgeGaugeOfHV A hUA XA YA := by
    funext e
    rw [hZeq, ← torusEdgeGaugeOfHV_inv, inv_inv, inv_inv]
    unfold torusEdgeGaugeOfHV
    split_ifs with he hord hord
    · rw [glTranspose_glReindex, ← map_inv, glReindex_glReindex, glReindex_glReindex]
    · rw [glReindex_glReindex, glReindex_glReindex]
    · rw [glReindex_glReindex, glReindex_glReindex]
    · rw [glTranspose_glReindex, ← map_inv, glReindex_glReindex, glReindex_glReindex]
  refine ⟨hbond, XA, YA, μ⁻¹, by rw [inv_pow, hμ, inv_one], fun v η σ => ?_⟩
  have hinv := perVertex_gauge_invert hbond Z hμ hPV v η σ
  rwa [hZinv] at hinv

/-- The gauge families of two pairs `(X, Y)` and `(X', Y')` that are proportional on the reference
edges come from proportional matrices.

Source: arXiv:1804.04964, Section 4, Theorem 3, line 1471 of
`Papers/1804.04964/paper_normal.tex`. -/
theorem exists_smul_of_torusEdgeGaugeOfHV_smul (A : Tensor (torusGraph width height) d)
    (hU : TorusUniformBondDim A.bondDim
      (A.bondDim (torusRightEdge 0)) (A.bondDim (torusUpEdge 0)))
    (hw : 2 < width) (hh : 2 < height)
    {X X' : GL (Fin (A.bondDim (torusRightEdge 0))) ℂ}
    {Y Y' : GL (Fin (A.bondDim (torusUpEdge 0))) ℂ}
    (hX : ∃ c : ℂˣ, (torusEdgeGaugeOfHV A hU X' Y' (torusRightEdge 0)).val =
      (c : ℂ) • (torusEdgeGaugeOfHV A hU X Y (torusRightEdge 0)).val)
    (hY : ∃ c : ℂˣ, (torusEdgeGaugeOfHV A hU X' Y' (torusUpEdge 0)).val =
      (c : ℂ) • (torusEdgeGaugeOfHV A hU X Y (torusUpEdge 0)).val) :
    ∃ cx cy : ℂˣ, X'.val = (cx : ℂ) • X.val ∧ Y'.val = (cy : ℂ) • Y.val := by
  obtain ⟨cx, hcx⟩ := hX
  obtain ⟨cy, hcy⟩ := hY
  rw [torusEdgeGaugeOfHV_rightEdge_zero A hU hw,
    torusEdgeGaugeOfHV_rightEdge_zero A hU hw] at hcx
  rw [torusEdgeGaugeOfHV_upEdge_zero A hU hh,
    torusEdgeGaugeOfHV_upEdge_zero A hU hh] at hcy
  have hXinv := gl_inv_coe_smul (W := (glTranspose X)⁻¹) (W' := (glTranspose X')⁻¹) hcx
  rw [inv_inv, inv_inv, glTranspose_coe, glTranspose_coe] at hXinv
  have hXeq : X'.val = ((cx⁻¹ : ℂˣ) : ℂ) • X.val := by
    have htr := congrArg Matrix.transpose hXinv
    rwa [Matrix.transpose_transpose, Matrix.transpose_smul, Matrix.transpose_transpose] at htr
  exact ⟨cx⁻¹, cy, hXeq, hcy⟩

/-- **Uniqueness clause of Theorem 3.**

Two pairs `(X, Y)` and `(X', Y')` realizing the Theorem 3 local gauge relation with
`λ^{width·height} = λ'^{width·height} = 1` differ by multiplicative constants.
Only the hypotheses on `A` are needed.

Source: arXiv:1804.04964, Section 4, Theorem 3, line 1471 of
`Papers/1804.04964/paper_normal.tex`. -/
theorem fundamentalTheorem_normalSquarePEPS_unique
    {A B : Tensor (torusGraph width height) d}
    (hA : IsTorusTranslationInvariant A) (hAn : IsNormalTorusRectanglePEPS A)
    (hw : 7 ≤ width) (hh : 7 ≤ height) (hbond : A.bondDim = B.bondDim)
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
  have hunique := torusGauge_unique_scalar_of_normalArcWindows
    (hAn.isNormalTorusArcWindowPEPS hA (by omega) (by omega)) hA (by omega) (by omega)
    (by omega) (by omega) hbond.symm (torusEdgeGaugeOfHV A hUA X Y)
    (torusEdgeGaugeOfHV A hUA X' Y') hPV_B hlam hPV'_B hlam'
  exact exists_smul_of_torusEdgeGaugeOfHV_smul A hUA (by omega) (by omega)
    (hunique (torusRightEdge 0)) (hunique (torusUpEdge 0))

end SingleHVMatrices

/-! ### Explicit four-leg component form on the torus -/

section FourLegForm

variable {width height d : ℕ} [NeZero width] [NeZero height]
variable [Fact (2 < width)] [Fact (2 < height)]

/-- At every torus site `p` (interior or seam), `gaugeVertex A (torusEdgeGaugeOfHV A hU X Y)`
in canonical four-leg coordinates `(north, east, south, west)` is the local four-leg action
`(Y on north)(Y⁻¹ on south)(X on west)(X⁻¹ on east)`.

Source: arXiv:1804.04964, Section 4, Theorem 3, lines 1453--1471 of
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

Source: arXiv:1804.04964, Section 4, Theorem 3, lines 1451--1472 of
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
