/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.FundamentalTheorem.Torus.TorusAbsorbedCovariance
public import TNLean.PEPS.FundamentalTheorem.Torus.TorusEdgeGaugeCovariance
import TNLean.PEPS.FundamentalTheorem.Torus.TorusWitnessTranslate
import TNLean.PEPS.FundamentalTheorem.Normal.RegionInsertion.ProportionalityFromAbsorbed

/-!
# Translation-covariant absorbing gauge families on the torus

An `EdgeCoeffIdentityWitness` at a torus edge `e` consists of a region whose boundary contains `e`
and of a conjugation-form coefficient identity at `e` realized by a gauge `Z_e`
(arXiv:1804.04964, Section 4, proof of Theorem 3, lines 1519--1544 of
`Papers/1804.04964/paper_normal.tex`). For a translation-invariant pair this identity is transported
along the translations. If `X e` is the orientation-adapted absorbing gauge of the transported
gauge, the identity becomes the bare-edge absorbed equality

> `edgeInsertedCoeff A e σ N = edgeInsertedCoeff (applyGauge B X) e σ (reindex N)`.

Every edge is the translate, by exactly one translation, of one horizontal or one vertical reference
edge. Hence one witness of each kind gives a translation-covariant gauge family which absorbs every
edge (`exists_torusCovariantAbsorbedGaugeFamily_of_edgeReferenceWitnesses`); see
`docs/paper-gaps/peps_normal_ft_section3_route.tex`, section "Closure on the torus".

## References

* [Molnár, Garre-Rubio, Pérez-García, Schuch, Cirac, *Normal projected entangled pair states
  generating the same state*, arXiv:1804.04964, Section 4, proof of Theorem 3, lines 1449--1572 of
  `Papers/1804.04964/paper_normal.tex`](https://arxiv.org/abs/1804.04964)
-/

@[expose] public section

section

open ManyBody (Edge)

open scoped BigOperators Matrix
namespace TNLean.PEPS
variable {width height d : ℕ} [NeZero width] [NeZero height]
variable [Fact (1 < width)] [Fact (1 < height)]

/-- Every edge of the torus is the translate, by exactly one translation, of exactly one of a given
horizontal and a given vertical edge. -/
private theorem bijective_translate_referenceEdges (hw : 2 < width) (hh : 2 < height)
    (ph pv : TorusVertex width height) :
    Function.Bijective fun x : Bool × ZMod width × ZMod height =>
      ManyBody.Edge.map (translate x.2.1 x.2.2)
        (if x.1 then torusRightEdge ph else torusUpEdge pv) := by
  have hhor (a : ZMod width) (b : ZMod height) :
      IsHorizontalTorusEdge (ManyBody.Edge.map (translate a b) (torusRightEdge ph)) :=
    translateEdge_eq_map a b _ ▸
      translateEdge_isHorizontal a b (isHorizontalTorusEdge_torusRightEdge ph)
  have hver (a : ZMod width) (b : ZMod height) :
      IsVerticalTorusEdge (ManyBody.Edge.map (translate a b) (torusUpEdge pv)) :=
    translateEdge_eq_map a b _ ▸ translateEdge_isVertical a b (isVerticalTorusEdge_torusUpEdge pv)
  refine ⟨?_, fun e => ?_⟩
  · rintro ⟨_ | _, a, b⟩ ⟨_ | _, a', b'⟩ h
    · obtain ⟨rfl, rfl⟩ := translate_param_unique_up hh pv h
      rfl
    · exact absurd ⟨hhor a' b', Eq.mp (congrArg _ h) (hver a b)⟩
        (torusEdge_not_horizontal_and_vertical _)
    · exact absurd ⟨hhor a b, Eq.mpr (congrArg _ h) (hver a' b')⟩
        (torusEdge_not_horizontal_and_vertical _)
    · obtain ⟨rfl, rfl⟩ := translate_param_unique_right hw ph h
      rfl
  · rcases torusEdge_horizontal_or_vertical e with he | he
    · obtain ⟨q, rfl⟩ := isHorizontalTorusEdge_eq_rightEdge he
      refine ⟨(true, q.1 - ph.1, q.2 - ph.2), ?_⟩
      simp [← translateEdge_eq_map, translateEdge_torusRightEdge]
    · obtain ⟨q, rfl⟩ := isVerticalTorusEdge_eq_upEdge he
      refine ⟨(false, q.1 - pv.1, q.2 - pv.2), ?_⟩
      simp [← translateEdge_eq_map, translateEdge_torusUpEdge]

/-- If every edge is the translate, by exactly one translation, of exactly one of the reference
edges `r i`, then coefficient witnesses at the reference edges determine a translation-covariant
absorbed gauge family: the absorbing gauges of the translated references. -/
private theorem exists_torusCovariantAbsorbedGaugeFamily_of_bijective
    {A B : Tensor (torusGraph width height) d}
    (hA : IsTorusTranslationInvariant A) (hB : IsTorusTranslationInvariant B)
    (hbd : A.bondDim = B.bondDim)
    (hposA : ∀ e : Edge (torusGraph width height), 0 < A.bondDim e)
    {I : Type*} (r : I → Edge (torusGraph width height))
    (hr : Function.Bijective fun x : I × ZMod width × ZMod height =>
      ManyBody.Edge.map (translate x.2.1 x.2.2) (r x.1))
    (Z Zref : (i : I) → GL (Fin (B.bondDim (r i))) ℂ)
    (w : (i : I) → EdgeCoeffIdentityWitness A B (r i) (Z i) (Zref i) (congr_fun hbd _))
    (hmem : ∀ i, (r i).val.1 ∈ (w i).region) :
    ∃ X : (e : Edge (torusGraph width height)) → GL (Fin (B.bondDim e)) ℂ,
      IsTranslationCovariantGaugeFamily B X ∧
      ∀ (e : Edge (torusGraph width height)) (σ : TorusVertex width height → Fin d)
        (N : Matrix (Fin (A.bondDim e)) (Fin (A.bondDim e)) ℂ),
        edgeInsertedCoeff A e σ N = edgeInsertedCoeff (applyGauge B X) e σ
          (Matrix.reindexAlgEquiv ℂ ℂ (finCongr (congr_fun hbd e)) N) := by
  let X := Equiv.piCongrLeft (fun e => GL (Fin (B.bondDim e)) ℂ) (Equiv.ofBijective _ hr)
    fun x => transportedAbsorbedGauge B hB (w x.1).region ⟨r x.1, (w x.1).isBoundary⟩ (Z x.1)
      x.2.1 x.2.2
  have hX (i : I) (a : ZMod width) (b : ZMod height) :
      X (ManyBody.Edge.map (translate a b) (r i)) =
        transportedAbsorbedGauge B hB (w i).region ⟨r i, (w i).isBoundary⟩ (Z i) a b :=
    Equiv.piCongrLeft_apply_apply _ (Equiv.ofBijective _ hr) _ (i, a, b)
  refine ⟨X, fun a b e => ?_, fun e σ N => ?_⟩
  · obtain ⟨⟨i, a₀, b₀⟩, rfl⟩ := hr.2 e
    dsimp only
    rw [translateEdge_translateEdge]
    intro h
    rw [hX, hX]
    exact transportedAbsorbedGauge_translate_pair B hB (w i).region ⟨r i, (w i).isBoundary⟩ (Z i)
      (hmem i) a₀ (a₀ + a) a b₀ (b₀ + b) b (by apply Prod.ext <;> simp <;> ring)
      (by apply Prod.ext <;> simp <;> ring) h
  · obtain ⟨⟨i, a, b⟩, rfl⟩ := hr.2 e
    refine edgeAbsorbed_of_conjIdentity A B _
      (boundaryEdgeMap (translate a b) (w i).region ⟨r i, (w i).isBoundary⟩) hbd _ X (hX i a b)
      hposA (fun M σ' τ' => ?_) σ N
    obtain ⟨σ, τ, rfl, rfl⟩ :=
      exists_regionPhysicalConfig_translate_preimage (d := d) a b (w i).region σ' τ'
    exact regionInsertedCoeff_translate_coeffIdentity_conj hA hB a b (w i).region
      ⟨r i, (w i).isBoundary⟩ (congr_fun hbd _) (Z i) (w i).hidZ _ _ rfl M σ τ

/-- Two distinguished-edge coefficient witnesses determine a translation-covariant
absorbed gauge family. One distinguished edge is horizontal and the other vertical;
the first stored endpoint of each edge belongs to its witnessing region.

The statement assumes only the supplied witnesses, translation invariance, matched
bond dimensions, positive bonds of the first tensor, and torus side lengths greater
than two. No rectangular shape is imposed on either witnessing region.

This is the witness-propagation step of arXiv:1804.04964, Section 4, proof of
Theorem 3, lines 1449--1544 of `Papers/1804.04964/paper_normal.tex`. -/
theorem exists_torusCovariantAbsorbedGaugeFamily_of_edgeReferenceWitnesses
    {A B : Tensor (torusGraph width height) d}
    (hA : IsTorusTranslationInvariant A) (hB : IsTorusTranslationInvariant B)
    (hw : 2 < width) (hh : 2 < height) (hbd : A.bondDim = B.bondDim)
    (hposA : ∀ e : Edge (torusGraph width height), 0 < A.bondDim e)
    (eh ev : Edge (torusGraph width height))
    (heh : IsHorizontalTorusEdge eh) (hev : IsVerticalTorusEdge ev)
    (Zh Zhref : GL (Fin (B.bondDim eh)) ℂ) (Zv Zvref : GL (Fin (B.bondDim ev)) ℂ)
    (wh : EdgeCoeffIdentityWitness A B eh Zh Zhref (congr_fun hbd eh))
    (wv : EdgeCoeffIdentityWitness A B ev Zv Zvref (congr_fun hbd ev))
    (hmemh : eh.val.1 ∈ wh.region) (hmemv : ev.val.1 ∈ wv.region) :
    ∃ X : (e : Edge (torusGraph width height)) → GL (Fin (B.bondDim e)) ℂ,
      IsTranslationCovariantGaugeFamily B X ∧
      ∀ (e : Edge (torusGraph width height)) (σ : TorusVertex width height → Fin d)
        (N : Matrix (Fin (A.bondDim e)) (Fin (A.bondDim e)) ℂ),
        edgeInsertedCoeff A e σ N = edgeInsertedCoeff (applyGauge B X) e σ
          (Matrix.reindexAlgEquiv ℂ ℂ (finCongr (congr_fun hbd e)) N) := by
  rcases isHorizontalTorusEdge_eq_rightEdge heh with ⟨ph, rfl⟩
  rcases isVerticalTorusEdge_eq_upEdge hev with ⟨pv, rfl⟩
  exact exists_torusCovariantAbsorbedGaugeFamily_of_bijective hA hB hbd hposA
    (fun i : Bool => if i then torusRightEdge ph else torusUpEdge pv)
    (bijective_translate_referenceEdges hw hh ph pv)
    (fun | true => Zh | false => Zv) (fun | true => Zhref | false => Zvref)
    (fun | true => wh | false => wv) (fun | true => hmemh | false => hmemv)

end TNLean.PEPS

end
