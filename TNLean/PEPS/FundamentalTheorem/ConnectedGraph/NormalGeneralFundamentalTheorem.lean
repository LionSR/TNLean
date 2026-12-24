/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.FundamentalTheorem.Normal.NormalBondDimension
public import TNLean.PEPS.FundamentalTheorem.Injective.GaugeAction
import TNLean.PEPS.FundamentalTheorem.Normal.NormalComparisonScalar
import TNLean.PEPS.FundamentalTheorem.Torus.TorusGaugeUniqueness
import TNLean.PEPS.FundamentalTheorem.Injective.FundamentalTheorem
import TNLean.PEPS.FundamentalTheorem.Normal.NormalEdgeGaugeFamily
import TNLean.PEPS.FundamentalTheorem.Normal.RegionInsertion.BlockRangeCoincidence
import TNLean.PEPS.FundamentalTheorem.Torus.TorusEdgeGaugeCovariance
import TNLean.PEPS.Injectivity.Region.RegionKernelDescent
import TNLean.PEPS.Injectivity.Region.UnionInjectivity

/-!
# The Fundamental Theorem for normal PEPS

This file assembles the general normal PEPS Fundamental Theorem
(arXiv:1804.04964, Section 3, theorem labelled `normal`, lines 1576--1583 of
`Papers/1804.04964/paper_normal.tex`): two normal PEPS on a connected finite
simple graph generating the same state, blocked into three partite injective
chains around every edge and admitting one-site-different injective regions
with injective complements at every site, have gauge-equivalent defining
tensors; and the gauges are unique up to a multiplicative constant on each
edge.

For a graph with several connected components the comparison retains
nonzero vertex scalars whose product is one. The edge gauges are again
determined up to a scalar at each edge.

The route follows the source.  The blocking hypotheses force equal bond
dimensions on every edge (`bondDim_eq_of_normalBlocking`, the isomorphism
rigidity of the source's Lemma `inj_isomorph`, lines 560--583, inherited
through the blocked coarse chains); they produce a per-edge absorbing gauge
family with the bare-edge absorbed equality at every edge
(`exists_normalAbsorbedGaugeFamily`); the one-site comparisons give a nonzero
scalar `λ_v` at every vertex with `A_v = λ_v · (gauge action of B at v)`
(`exists_normalPerVertexScalar`); the closed state pins `∏_v λ_v = 1`
(`prod_perVertexScalar_eq_one_of_regionInjective`); and on the connected graph
the scalars are absorbed into the edge gauges by the oriented-incidence solve
of the injective Fundamental Theorem (`exists_edgeScalars_of_connected`,
`perVertex_gauge_identity`), leaving the scalar-free gauge relation
`GaugeEquiv A B`.  This matches the source remark after the theorem: the
statement holds at fixed system size with no translation invariance, the
proportionality constants being absorbed into the gauges.

The hypotheses beyond the source's wording are documented:

* **Shared blockings (the source's pair reading):** the blocking hypotheses
  are instantiated at the conjunction predicate
  (`regionInjectivityDataPair`): one family of regions, each injective for
  both tensors at once.  This is the source's hypothesis, not an added
  restriction: the theorem blocks both states by one blocking ("*they* can be
  blocked into three partite injective MPS around every edge", lines
  1577--1579 of `Papers/1804.04964/paper_normal.tex`); the proof it
  generalizes chooses the regions once and feeds the two blocked chains, over
  the same tripartition, to the isomorphism lemma, whose statement requires
  all six blocks injective (lines 254--278, applied at lines 1475--1498); and
  the final comparison contracts both tensors over the same
  one-site-different regions, with all four blocked tensors injective by its
  comparison lemma (lines 1067--1093, applied at lines 1519--1544).  See
  `TNLean.PEPS.Injectivity.Normal.NormalPairBlocking` and
  `docs/paper-gaps/peps_normal_ft_section3_route.tex`.
* **Single crossing edge (the source's chain blocking):** the hypothesis
  `hsingle` — each distinguished edge is the entire bond between the red and
  blue blocks — is the chain structure carried by the source's "blocked into
  three partite injective MPS around every edge", not an added restriction:
  the source's blocking around an edge takes the edge as the bond between its
  first two parties, and the proof reads the resulting gauge as living on that
  edge (lines 981--1009, 1037, and 1475--1498 of
  `Papers/1804.04964/paper_normal.tex`).  It is stated explicitly because the
  recorded blocking bundle does not carry it as a field (see
  `docs/paper-gaps/peps_normal_ft_section3_route.tex`).
* **Local fix (nonzero virtual spaces):** the source treats the virtual bond
  spaces as nonzero (arXiv:1804.04964, lines 582 and 1037 of
  `Papers/1804.04964/paper_normal.tex`) without listing this among the
  hypotheses.  The theorems here take `NormalPEPSPairHypotheses`, whose fields
  `bondDim_pos_left` and `bondDim_pos_right` carry the convention.  Documented
  in `docs/paper-gaps/peps_injective_ft_section3_route.tex`.
* Connectivity is the faithfulness fix of the injective Fundamental Theorem, backed by a
  machine-checked counterexample
  (`docs/paper-gaps/peps_gaugeConsistency_connectivity_gap.tex`); the scalar
  absorption is exactly the step that requires connectivity.

The source's remark following the theorem (line 1584 of
`Papers/1804.04964/paper_normal.tex`) — for a translationally invariant
system the gauges are also translationally invariant, provided the
proportionality constants are not absorbed into the gauges — is delivered on
the torus, the development's translation-invariant setting:
`exists_translationCovariantGauge_of_normalArcWindows_sameState` constructs a
translation-covariant gauge family (`IsTranslationCovariantGaugeFamily`) and
keeps the single scalar `λ` with `λ^{nm} = 1` separate from the gauges, exactly
the source's parenthetical.  The present connected-graph statement takes the
other branch of the remark: the per-vertex constants are absorbed into the
edge gauges.

## References

* [Molnár, Garre-Rubio, Pérez-García, Schuch, Cirac, *Normal projected
  entangled pair states generating the same state*, arXiv:1804.04964,
  Section 3, theorem labelled `normal`, lines 1576--1583 of
  `Papers/1804.04964/paper_normal.tex`](https://arxiv.org/abs/1804.04964)
-/

@[expose] public section

open ManyBody (Edge)

open scoped BigOperators Matrix

namespace TNLean
namespace PEPS

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}

/-! ### Arbitrary graphs with vertex scalars -/

open scoped Classical in
/-- On any finite graph, equal normal PEPS satisfying the common edge
blockings and the one-site comparisons differ by one invertible gauge per
edge and a nonzero scalar at each vertex. The product of the vertex scalars
is one.

This is the conclusion of arXiv:1804.04964, theorem labelled `normal`,
lines 1576–1583, with the proportionality factors from the proof
(lines 1519–1571) retained. See
`docs/paper-gaps/peps_gaugeConsistency_connectivity_gap.tex`. -/
theorem fundamentalTheorem_normalPEPS_with_vertex_scalars
    (A B : Tensor G d) (h : NormalPEPSPairHypotheses A B)
    (hsingle : ∀ e g : Edge G,
      IsCrossingEdge (G := G) A (h.edgeBlocking.red e) (h.edgeBlocking.blue e) g ↔ g = e)
    (hAB : SameState A B) (hd : 0 < d) :
    ∃ (hbond : A.bondDim = B.bondDim) (Z : (e : Edge G) → GL (Fin (B.bondDim e)) ℂ)
      (c : V → ℂˣ), (∏ v, c v) = 1 ∧
      ∀ (v : V) (η : (ie : IncidentEdge G v) → Fin (A.bondDim ie.val)) (σ : Fin d),
        A.component v η σ = (c v : ℂ) * gaugeVertex B Z v
          (fun ie ↦ Fin.cast (congr_fun hbond ie.val) (η ie)) σ := by
  classical
  have hbond : A.bondDim = B.bondDim := bondDim_eq_of_normalBlocking A B h hsingle hAB hd
  obtain ⟨Z, hedge⟩ := exists_normalAbsorbedGaugeFamily A B h.toNormalPEPSBlockingHypotheses
    hsingle hbond hAB hd h.bondDim_pos_left h.bondDim_pos_right
  have hv := exists_normalPerVertexScalar A B h.toNormalPEPSBlockingHypotheses
    hbond hAB h.bondDim_pos_left Z hedge
  choose c hcne hcPV using hv
  refine ⟨hbond, Z, fun v ↦ Units.mk0 (c v) (hcne v), ?_, hcPV⟩
  rcases isEmpty_or_nonempty V with hV | hV
  · exact Finset.prod_of_isEmpty _
  · obtain ⟨v₀⟩ := hV
    apply Units.ext
    rw [Units.val_one, Units.coe_prod]
    simp only [Units.val_mk0]
    exact prod_perVertexScalar_eq_one_of_regionInjective A B
      (h.oneSiteSeparation.withoutSite v₀)
      (h.oneSiteSeparation.withoutSite_injective v₀).1
      (h.oneSiteSeparation.withoutSite_complement_injective v₀).1
      h.bondDim_pos_left hAB Z hbond c hcPV

/-! ### Existence of the local gauge -/

/-- **Fundamental Theorem for normal PEPS on a connected graph**
(arXiv:1804.04964, Section 3, theorem labelled `normal`).

Two normal PEPS tensors on a connected finite simple graph
(`NormalPEPSPairHypotheses`: every edge carries a three-region injective
blocking shared by both tensors, every site admits one-site-different injective
regions with injective complements, also shared, and both tensors have nonzero
virtual bond spaces), with each distinguished edge the single red-to-blue
crossing of its frame and the same state, are gauge equivalent: there are
invertible edge matrices relating the defining tensors with no leftover
scalar.

The bond-dimension equality is not assumed: the blocking hypotheses force it
on every edge (`bondDim_eq_of_normalBlocking`), as in the source, where the
insertion correspondence of Lemma `inj_isomorph` is an algebra isomorphism
between the two full bond matrix algebras, so the bond dimensions agree
(lines 560--583 of `Papers/1804.04964/paper_normal.tex`).

The per-vertex scalars `λ_v` produced by the one-site comparisons satisfy
`∏_v λ_v = 1` by the closed state equality, so on the connected graph they are
absorbed into the edge gauges, as in the source's remark that the
proportionality constants can be incorporated into the gauge transformations.

**Shared blockings (the source's pair reading):** the pair predicate
instantiates one blocking for the two states, each region injective for both
tensors, as in the source, where one choice of regions blocks both networks
and the two comparison lemmas take the blocked chains of both tensors over
the same regions (arXiv:1804.04964, lines 1577--1579, 1475--1498, and
1519--1544 of `Papers/1804.04964/paper_normal.tex`); see
`TNLean.PEPS.Injectivity.Normal.NormalPairBlocking` and the module docstring.

**Single crossing edge (the source's chain blocking):** the hypothesis
`hsingle` is the formal content of blocking *around* each edge — the
distinguished edge is the entire bond between the first two parties of the
three-site chain, as the source's blocking construction and the Theorem 3
regions realize it (arXiv:1804.04964, lines 981--1009 and 1475--1498 of
`Papers/1804.04964/paper_normal.tex`); see
`docs/paper-gaps/peps_normal_ft_section3_route.tex`.  Connectivity is the
counterexample-backed faithfulness fix of the injective Fundamental Theorem
(`docs/paper-gaps/peps_gaugeConsistency_connectivity_gap.tex`).

Source: arXiv:1804.04964, Section 3, theorem labelled `normal`, lines
1576--1583 of `Papers/1804.04964/paper_normal.tex`. -/
theorem fundamentalTheorem_normalPEPS
    (A B : Tensor G d) (h : NormalPEPSPairHypotheses A B)
    (hsingle : ∀ e g : Edge G,
      IsCrossingEdge (G := G) A (h.edgeBlocking.red e) (h.edgeBlocking.blue e) g ↔ g = e)
    (hAB : SameState A B) (hd : 0 < d) (hconn : G.Connected) :
    GaugeEquiv A B := by
  classical
  obtain ⟨hbond, Z, c, hprod, hcPV⟩ :=
    fundamentalTheorem_normalPEPS_with_vertex_scalars A B h hsingle hAB hd
  let t (v : V) := (c v)⁻¹
  have htprod : (∏ v, t v) = 1 := by
    simp only [t, Finset.prod_inv_distrib, hprod, inv_one]
  obtain ⟨s, hs⟩ := exists_edgeScalars_of_connected hconn t htprod
  refine ⟨hbond, globalGauge A B hbond Z s, ?_⟩
  intro v η σ
  have hcs : ∏ ie : IncidentEdge G v, (edgeScalarUnit (G := G) s v ie : ℂ) = (↑(c v) : ℂ)⁻¹ := by
    have hsv := hs v
    rw [orientedIncidence] at hsv
    have hval : ((∏ ie : IncidentEdge G v, edgeScalarUnit (G := G) s v ie : ℂˣ) : ℂ)
        = (↑(c v) : ℂ)⁻¹ := by
      rw [hsv]
      simp [t]
    rwa [Units.coe_prod] at hval
  exact perVertex_gauge_identity A B hbond Z s v (c v) (c v).ne_zero hcs
    (fun η σ => hcPV v η σ) η σ

/-! ### Uniqueness of the gauges up to a multiplicative constant

The last clause of the source theorem.  Two gauge families realizing the
scalar-free per-vertex relation each induce the bare-edge absorbed equality at
every edge, and on the single boundary edge of any region at which the first
tensor is region- and complement-injective the absorbing gauges induce the same
conjugation map, hence differ by a nonzero scalar. -/

open scoped Classical in
/-- **Per-edge uniqueness of an absorbing gauge family, from a comparison
region.**

Two gauge families `X`, `X'` both realizing the bare-edge absorbed equality at
the boundary edge `f.1` of a region `R` at which `B` is region- and
complement-injective are proportional at that edge: `X' f.1 = c · X f.1` for a
nonzero scalar `c`.  This is the graph-general form of
`torusAbsorbedGauge_unique_scalar_of_region`: both families induce the
conjugation-form coefficient identity at `R`, `f`
(`regionConjIdentity_of_edgeAbsorbed`), the region-insertion transfer map is
determined by the identity (`gaugeConj_eq_of_coeffIdentities`), so the two
absorbing gauges differ by a scalar (`gl_conj_unique_scalar`), and unwinding
the orientation adaptation gives the proportionality of the gauges themselves.

Source: arXiv:1804.04964, Section 3, theorem labelled `normal`, lines
1576--1583 (the gauges are unique up to a multiplicative constant), via the
conjugator determinacy of the isomorphism lemma, lines 560--583 of
`Papers/1804.04964/paper_normal.tex`. -/
theorem absorbedGauge_unique_scalar_of_region
    (A B : Tensor G d) (hbd : A.bondDim = B.bondDim)
    (R : Finset V) (f : {f : Edge G // ManyBody.IsRegionBoundaryEdge (G := G) R f})
    (hRB : RegionBlockedTensorInjective (G := G) B R)
    (hCB : RegionBlockedTensorInjective (G := G) B (Finset.univ \ R))
    (hposB : ∀ g : Edge G, 0 < B.bondDim g)
    (X X' : (g : Edge G) → GL (Fin (B.bondDim g)) ℂ)
    (hedgeX : ∀ (σ : V → Fin d)
      (N : Matrix (Fin (A.bondDim f.val)) (Fin (A.bondDim f.val)) ℂ),
      edgeInsertedCoeff (G := G) A f.val σ N =
        edgeInsertedCoeff (G := G) (applyGauge B X) f.val σ
          (Matrix.reindexAlgEquiv ℂ ℂ (finCongr (congr_fun hbd f.val)) N))
    (hedgeX' : ∀ (σ : V → Fin d)
      (N : Matrix (Fin (A.bondDim f.val)) (Fin (A.bondDim f.val)) ℂ),
      edgeInsertedCoeff (G := G) A f.val σ N =
        edgeInsertedCoeff (G := G) (applyGauge B X') f.val σ
          (Matrix.reindexAlgEquiv ℂ ℂ (finCongr (congr_fun hbd f.val)) N)) :
    ∃ c : ℂˣ, (X' f.val : Matrix (Fin (B.bondDim f.val)) (Fin (B.bondDim f.val)) ℂ) =
      (c : ℂ) • (X f.val : Matrix (Fin (B.bondDim f.val)) (Fin (B.bondDim f.val)) ℂ) := by
  -- The two absorbing gauges induce the same conjugation map.
  have hconj : ∀ N : Matrix (Fin (B.bondDim f.val)) (Fin (B.bondDim f.val)) ℂ,
      (absorbedBoundaryGauge (G := G) B R f (X f.val) :
          Matrix (Fin (B.bondDim f.val)) (Fin (B.bondDim f.val)) ℂ) * N *
        (↑(absorbedBoundaryGauge (G := G) B R f (X f.val))⁻¹ :
          Matrix (Fin (B.bondDim f.val)) (Fin (B.bondDim f.val)) ℂ) =
      (absorbedBoundaryGauge (G := G) B R f (X' f.val) :
          Matrix (Fin (B.bondDim f.val)) (Fin (B.bondDim f.val)) ℂ) * N *
        (↑(absorbedBoundaryGauge (G := G) B R f (X' f.val))⁻¹ :
          Matrix (Fin (B.bondDim f.val)) (Fin (B.bondDim f.val)) ℂ) := by
    intro N
    obtain ⟨M, rfl⟩ :=
      (Matrix.reindexAlgEquiv ℂ ℂ (finCongr (congr_fun hbd f.val))).surjective N
    exact gaugeConj_eq_of_coeffIdentities A B R f hRB hCB hposB
      (hE₁ := congr_fun hbd f.val) (hE₂ := congr_fun hbd f.val)
      (absorbedBoundaryGauge (G := G) B R f (X f.val))
      (absorbedBoundaryGauge (G := G) B R f (X' f.val))
      (fun M σ τ => regionConjIdentity_of_edgeAbsorbed A B hbd X R f hedgeX M σ τ)
      (fun M σ τ => regionConjIdentity_of_edgeAbsorbed A B hbd X' R f hedgeX' M σ τ) M
  obtain ⟨c, hc⟩ := gl_conj_unique_scalar
    (absorbedBoundaryGauge (G := G) B R f (X f.val))
    (absorbedBoundaryGauge (G := G) B R f (X' f.val)) hconj
  -- Unwind the orientation adaptation on each branch.
  by_cases hmem : f.val.val.1 ∈ R
  · refine ⟨c, ?_⟩
    have hZ : absorbedBoundaryGauge (G := G) B R f (X f.val) = glTranspose (X f.val) := by
      unfold absorbedBoundaryGauge; rw [ite_eq_left hmem]
    have hZ' : absorbedBoundaryGauge (G := G) B R f (X' f.val) = glTranspose (X' f.val) := by
      unfold absorbedBoundaryGauge; rw [ite_eq_left hmem]
    rw [hZ, hZ', glTranspose_coe, glTranspose_coe] at hc
    have htr := congrArg Matrix.transpose hc
    rwa [Matrix.transpose_transpose, Matrix.transpose_smul, Matrix.transpose_transpose] at htr
  · refine ⟨c⁻¹, ?_⟩
    have hZ : absorbedBoundaryGauge (G := G) B R f (X f.val) = (X f.val)⁻¹ := by
      unfold absorbedBoundaryGauge; rw [ite_eq_right hmem]
    have hZ' : absorbedBoundaryGauge (G := G) B R f (X' f.val) = (X' f.val)⁻¹ := by
      unfold absorbedBoundaryGauge; rw [ite_eq_right hmem]
    rw [hZ, hZ'] at hc
    have hinv := gl_inv_coe_smul (W := (X f.val)⁻¹) (W' := (X' f.val)⁻¹) hc
    rwa [inv_inv, inv_inv] at hinv

open scoped Classical in
/-- In the normal PEPS comparison with vertex scalars of total product one,
two edge-gauge families differ by a nonzero scalar on each edge. The vertex
scalars cancel from every edge insertion, so the comparison of the two
blocked chains determines the edge conjugation.

Source: arXiv:1804.04964, theorem labelled `normal`, lines 1576–1583, and the
conjugator comparison at lines 560–583. -/
theorem fundamentalTheorem_normalPEPS_with_vertex_scalars_gauge_unique
    (A B : Tensor G d) (h : NormalPEPSPairHypotheses A B)
    (hbond : A.bondDim = B.bondDim)
    (X Y : (e : Edge G) → GL (Fin (B.bondDim e)) ℂ) (c f : V → ℂˣ)
    (hc : (∏ v, c v) = 1) (hf : (∏ v, f v) = 1)
    (hX : ∀ (v : V) (η : (ie : IncidentEdge G v) → Fin (A.bondDim ie.val)) (σ : Fin d),
      A.component v η σ = (c v : ℂ) * gaugeVertex B X v
        (fun ie ↦ Fin.cast (congr_fun hbond ie.val) (η ie)) σ)
    (hY : ∀ (v : V) (η : (ie : IncidentEdge G v) → Fin (A.bondDim ie.val)) (σ : Fin d),
      A.component v η σ = (f v : ℂ) * gaugeVertex B Y v
        (fun ie ↦ Fin.cast (congr_fun hbond ie.val) (η ie)) σ)
    (e : Edge G) :
    ∃ a : ℂˣ, (Y e : Matrix (Fin (B.bondDim e)) (Fin (B.bondDim e)) ℂ) =
      (a : ℂ) • (X e : Matrix (Fin (B.bondDim e)) (Fin (B.bondDim e)) ℂ) := by
  classical
  have hedge (Z : (g : Edge G) → GL (Fin (B.bondDim g)) ℂ) (s : V → ℂˣ)
      (hs : (∏ v, s v) = 1)
      (hZ : ∀ (v : V) (η : (ie : IncidentEdge G v) → Fin (A.bondDim ie.val)) (σ : Fin d),
        A.component v η σ = (s v : ℂ) * gaugeVertex B Z v
          (fun ie ↦ Fin.cast (congr_fun hbond ie.val) (η ie)) σ)
      (σ : V → Fin d) (N : Matrix (Fin (A.bondDim e)) (Fin (A.bondDim e)) ℂ) :
      edgeInsertedCoeff (G := G) A e σ N =
        edgeInsertedCoeff (G := G) (applyGauge B Z) e σ
          (Matrix.reindexAlgEquiv ℂ ℂ (finCongr (congr_fun hbond e)) N) := by
    have hs' : ∏ v, (s v : ℂ) = 1 := by rw [← Units.coe_prod, hs, Units.val_one]
    rw [edgeInsertedCoeff_eq_prod_mul_reindexTensor A (applyGauge B Z) hbond
      (fun v ↦ (s v : ℂ)) hZ e σ N, hs', one_mul,
      edgeInsertedCoeff_reindexTensor (applyGauge B Z) hbond e σ N]
    rfl
  let D := h.edgeBlocking.blockingData e
  have hbdry : ManyBody.IsRegionBoundaryEdge (G := G) D.pairRight.red e :=
    Or.inl ⟨D.left_mem_red, Finset.disjoint_right.mp D.red_disjoint_blue D.right_mem_blue⟩
  exact absorbedGauge_unique_scalar_of_region A B hbond D.pairRight.red ⟨e, hbdry⟩
    (regionBlockedTensorInjective_red D.pairRight)
    (regionBlockedTensorInjective_host D.pairRight h.bondDim_pos_right)
    h.bondDim_pos_right X Y (hedge X c hc hX) (hedge Y f hf hY)

open scoped Classical in
/-- **The bare-edge absorbed equality from a scalar per-vertex relation.**

If `A` satisfies `A_v = λ · (gauge action of B at v)` at every vertex with
`λ^{|V|} = 1`, then the bare-edge absorbed equality holds at every edge.  This
is the graph-general form of the torus `edgeAbsorbed_of_perVertex`: the
edge-inserted coefficient picks up one factor of `λ` per site
(`edgeInsertedCoeff_eq_pow_card_mul_reindexTensor`).

Source: arXiv:1804.04964, Section 3, proof of Theorem 3, lines 1449--1471 of
`Papers/1804.04964/paper_normal.tex`. -/
theorem edgeAbsorbed_of_perVertex_card
    (A B : Tensor G d) (hbond : A.bondDim = B.bondDim)
    (X : (g : Edge G) → GL (Fin (B.bondDim g)) ℂ) {lam : ℂ}
    (hPV : ∀ (v : V) (η : (ie : IncidentEdge G v) → Fin (A.bondDim ie.val)) (σ : Fin d),
      A.component v η σ =
        lam * gaugeVertex B X v (fun ie => Fin.cast (congr_fun hbond ie.val) (η ie)) σ)
    (hlam : lam ^ (Fintype.card V) = 1)
    (e : Edge G) (σ : V → Fin d)
    (N : Matrix (Fin (A.bondDim e)) (Fin (A.bondDim e)) ℂ) :
    edgeInsertedCoeff (G := G) A e σ N =
      edgeInsertedCoeff (G := G) (applyGauge B X) e σ
        (Matrix.reindexAlgEquiv ℂ ℂ (finCongr (congr_fun hbond e)) N) := by
  have hscale := edgeInsertedCoeff_eq_pow_card_mul_reindexTensor A (applyGauge B X) hbond lam
    hPV e σ N
  rw [hscale, edgeInsertedCoeff_reindexTensor (applyGauge B X) hbond e σ N, hlam, one_mul]
  rfl

open scoped Classical in
/-- **Uniqueness clause of the Fundamental Theorem for normal PEPS**
(arXiv:1804.04964, Section 3, theorem labelled `normal`: the gauges are unique
up to a multiplicative constant).

Two gauge families `X`, `X'` each realizing the scalar-free gauge relation of
`fundamentalTheorem_normalPEPS` — `B_v = (gauge action of A at v)` at every
vertex — are proportional at every edge: `X' e = c · X e` for a nonzero
scalar `c`.  Each relation yields the bare-edge absorbed equality with the
roles of the two tensors exchanged (`edgeAbsorbed_of_perVertex_card` with
scalar `1`), and the equalities determine the gauge at `e` up to a scalar on
the red block of `e`'s frame (`absorbedGauge_unique_scalar_of_region`), whose
block and host injectivity for the first tensor come from the blocking
hypotheses and union closure.

Source: arXiv:1804.04964, Section 3, theorem labelled `normal`, lines
1576--1583 of `Papers/1804.04964/paper_normal.tex`. -/
theorem fundamentalTheorem_normalPEPS_gauge_unique
    (A B : Tensor G d) (h : NormalPEPSPairHypotheses A B)
    (hbond : A.bondDim = B.bondDim)
    (X X' : (e : Edge G) → GL (Fin (A.bondDim e)) ℂ)
    (hX : ∀ (v : V) (η : (ie : IncidentEdge G v) → Fin (A.bondDim ie.val)) (σ : Fin d),
      B.component v (fun ie => Fin.cast (congr_fun hbond ie.val) (η ie)) σ =
        gaugeVertex A X v η σ)
    (hX' : ∀ (v : V) (η : (ie : IncidentEdge G v) → Fin (A.bondDim ie.val)) (σ : Fin d),
      B.component v (fun ie => Fin.cast (congr_fun hbond ie.val) (η ie)) σ =
        gaugeVertex A X' v η σ)
    (e : Edge G) :
    ∃ c : ℂˣ, (X' e : Matrix (Fin (A.bondDim e)) (Fin (A.bondDim e)) ℂ) =
      (c : ℂ) • (X e : Matrix (Fin (A.bondDim e)) (Fin (A.bondDim e)) ℂ) := by
  classical
  have hposA := h.bondDim_pos_left
  -- The scalar-free relation in the exchanged-roles per-vertex form.
  have hswap : ∀ (Y : (g : Edge G) → GL (Fin (A.bondDim g)) ℂ),
      (∀ (v : V) (η : (ie : IncidentEdge G v) → Fin (A.bondDim ie.val)) (σ : Fin d),
        B.component v (fun ie => Fin.cast (congr_fun hbond ie.val) (η ie)) σ =
          gaugeVertex A Y v η σ) →
      ∀ (v : V) (ζ : (ie : IncidentEdge G v) → Fin (B.bondDim ie.val)) (σp : Fin d),
        B.component v ζ σp =
          (1 : ℂ) * gaugeVertex A Y v
            (fun ie => Fin.cast (congr_fun hbond.symm ie.val) (ζ ie)) σp := by
    intro Y hY v ζ σp
    rw [one_mul]
    have hζ : (fun ie : IncidentEdge G v => Fin.cast (congr_fun hbond ie.val)
        (Fin.cast (congr_fun hbond.symm ie.val) (ζ ie))) = ζ := by
      funext ie
      exact Fin.ext (by simp)
    have hcomp := hY v (fun ie => Fin.cast (congr_fun hbond.symm ie.val) (ζ ie)) σp
    rwa [hζ] at hcomp
  -- The exchanged-roles bare-edge absorbed equality at `e` for both families.
  have hone : (1 : ℂ) ^ (Fintype.card V) = 1 := one_pow _
  have hedgeX := fun (σ : V → Fin d)
      (N : Matrix (Fin (B.bondDim e)) (Fin (B.bondDim e)) ℂ) =>
    edgeAbsorbed_of_perVertex_card B A hbond.symm X (hswap X hX) hone e σ N
  have hedgeX' := fun (σ : V → Fin d)
      (N : Matrix (Fin (B.bondDim e)) (Fin (B.bondDim e)) ℂ) =>
    edgeAbsorbed_of_perVertex_card B A hbond.symm X' (hswap X' hX') hone e σ N
  -- The comparison region: the red block of `e`'s frame, injective for `A`.
  set D := h.edgeBlocking.blockingData e with hD
  have hRA : RegionBlockedTensorInjective (G := G) A D.pairLeft.red :=
    regionBlockedTensorInjective_red D.pairLeft
  have hCA : RegionBlockedTensorInjective (G := G) A (Finset.univ \ D.pairLeft.red) :=
    regionBlockedTensorInjective_host D.pairLeft hposA
  have hbdry : ManyBody.IsRegionBoundaryEdge (G := G) D.pairLeft.red e :=
    Or.inl ⟨D.left_mem_red,
      Finset.disjoint_right.mp D.red_disjoint_blue D.right_mem_blue⟩
  exact absorbedGauge_unique_scalar_of_region B A hbond.symm D.pairLeft.red
    ⟨e, hbdry⟩ hRA hCA hposA X X' hedgeX hedgeX'

end PEPS
end TNLean

/-! ### Disconnected normal PEPS with no edge gauge -/

section DisconnectedGraphCounterexample

open ManyBody (Edge)
open scoped BigOperators

namespace TNLean.PEPS

/-- The graph on three vertices without edges. -/
abbrev isolatedGraph : SimpleGraph (Fin 3) := ⊥

private instance : DecidableRel isolatedGraph.Adj :=
  inferInstanceAs (DecidableRel (⊥ : SimpleGraph (Fin 3)).Adj)

private instance : IsEmpty (Edge isolatedGraph) := ⟨fun e ↦ e.property.2⟩

private instance (v : Fin 3) : IsEmpty (IncidentEdge isolatedGraph v) :=
  ⟨fun e ↦ isEmptyElim e.val⟩

private def isolatedTensor (a : Fin 3 → ℂ) : Tensor isolatedGraph 1 where
  bondDim := fun e ↦ isEmptyElim e
  component := fun v _ _ ↦ a v

private theorem isolatedTensor_isVertexInjective (a : Fin 3 → ℂ) (ha : ∀ v, a v ≠ 0) :
    IsVertexInjective (isolatedTensor a) := by
  intro v
  rw [linearIndependent_unique_iff]
  intro hv
  exact ha v (congr_fun hv 0)

private theorem stateCoeff_isolatedTensor (a : Fin 3 → ℂ) (σ : Fin 3 → Fin 1) :
    stateCoeff (isolatedTensor a) σ = ∏ v, a v := by
  let : Unique (VirtualConfig (isolatedTensor a)) := Pi.uniqueOfIsEmpty _
  rw [stateCoeff, Fintype.sum_unique]
  rfl

private theorem gaugeVertex_isolatedTensor (a : Fin 3 → ℂ)
    (X : (e : Edge isolatedGraph) → GL (Fin ((isolatedTensor a).bondDim e)) ℂ)
    (v : Fin 3) (η : (ie : IncidentEdge isolatedGraph v) → Fin ((isolatedTensor a).bondDim ie.val))
    (σ : Fin 1) : gaugeVertex (isolatedTensor a) X v η σ = a v := by
  let : Unique (LocalVirtualConfig (isolatedTensor a) v) := Pi.uniqueOfIsEmpty _
  rw [gaugeVertex, Fintype.sum_unique, Finset.prod_of_isEmpty, one_mul]
  rfl

/-- Three isolated vertices give normal PEPS satisfying the blocking and
one-site comparison hypotheses of arXiv:1804.04964, theorem labelled `normal`,
lines 1576–1583, for which the local edge-gauge conclusion fails. All one-site
comparison regions and their complements may be taken nonempty. See
`docs/paper-gaps/peps_gaugeConsistency_connectivity_gap.tex`. -/
theorem exists_normalPEPS_sameState_not_gaugeEquiv :
    ∃ (A B : Tensor (⊥ : SimpleGraph (Fin 3)) 1)
      (h : NormalPEPSPairHypotheses A B),
      (∀ e g : Edge (⊥ : SimpleGraph (Fin 3)),
        IsCrossingEdge (G := (⊥ : SimpleGraph (Fin 3))) A (h.edgeBlocking.red e)
          (h.edgeBlocking.blue e) g ↔ g = e) ∧
      (∀ v, (h.oneSiteSeparation.withSite v).Nonempty ∧
        (h.oneSiteSeparation.withoutSite v).Nonempty ∧
        (Finset.univ \ h.oneSiteSeparation.withSite v).Nonempty ∧
        (Finset.univ \ h.oneSiteSeparation.withoutSite v).Nonempty) ∧
      SameState A B ∧ ¬ GaugeEquiv A B := by
  let a : Fin 3 → ℂ := ![2, 3, 1]
  let b : Fin 3 → ℂ := ![6, 1, 1]
  let A := isolatedTensor a
  let B := isolatedTensor b
  have ha (v : Fin 3) : a v ≠ 0 := by fin_cases v <;> norm_num [a]
  have hb (v : Fin 3) : b v ≠ 0 := by fin_cases v <;> norm_num [b]
  have hI (R : Finset (Fin 3)) :
      (regionInjectivityDataPair (regionInjectivityDataOf (G := isolatedGraph) A)
        (regionInjectivityDataOf (G := isolatedGraph) B)).IsInjective R :=
    ⟨regionBlockedTensorInjective_of_isVertexInjective A R
      (isolatedTensor_isVertexInjective a ha)
      (fun e ↦ isEmptyElim e),
    regionBlockedTensorInjective_of_isVertexInjective B R
      (isolatedTensor_isVertexInjective b hb)
      (fun e ↦ isEmptyElim e)⟩
  let h : NormalPEPSPairHypotheses A B :=
    { edgeBlocking := ⟨fun e ↦ isEmptyElim e⟩
      oneSiteSeparation :=
        { withSite := fun v ↦ {v, v + 1}
          withoutSite := fun v ↦ {v + 1}
          withSite_injective := fun v ↦ hI _
          withoutSite_injective := fun v ↦ hI _
          withSite_complement_injective := fun v ↦ hI _
          withoutSite_complement_injective := fun v ↦ hI _
          site_mem_withSite := by simp
          site_notMem_withoutSite := by intro v; fin_cases v <;> decide
          agree_away := by intro v w hw; simp [hw] }
      bondDim_pos_left := fun e ↦ isEmptyElim e
      bondDim_pos_right := fun e ↦ isEmptyElim e }
  refine ⟨A, B, h, fun e ↦ isEmptyElim e, ?_, ?_, ?_⟩
  · intro v
    change ({v, v + 1} : Finset (Fin 3)).Nonempty ∧
      ({v + 1} : Finset (Fin 3)).Nonempty ∧
      (Finset.univ \ {v, v + 1}).Nonempty ∧
      (Finset.univ \ {v + 1}).Nonempty
    fin_cases v <;> decide
  · intro σ
    change stateCoeff (isolatedTensor a) σ = stateCoeff (isolatedTensor b) σ
    rw [stateCoeff_isolatedTensor, stateCoeff_isolatedTensor]
    norm_num [Fin.prod_univ_three, a, b]
  · rintro ⟨hd, X, hX⟩
    let η : (e : IncidentEdge isolatedGraph 0) → Fin (A.bondDim e.val) := fun e ↦ isEmptyElim e
    have hc := hX 0 η 0
    change b 0 = gaugeVertex (isolatedTensor a) X 0 η 0 at hc
    rw [gaugeVertex_isolatedTensor] at hc
    norm_num [a, b] at hc

end TNLean.PEPS

end DisconnectedGraphCounterexample
