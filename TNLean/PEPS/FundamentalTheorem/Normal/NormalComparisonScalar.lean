/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.PEPS.Injectivity.Normal.NormalPairBlocking
import TNLean.PEPS.FundamentalTheorem.Normal.BlockingDataEdgeGauge
import TNLean.PEPS.FundamentalTheorem.Normal.NormalEdgeGaugeFamily
import TNLean.PEPS.Injectivity.Normal.NormalSquareInjectivity
import TNLean.PEPS.FundamentalTheorem.Normal.RegionInsertion.ProportionalityFromAbsorbed
import TNLean.PEPS.FundamentalTheorem.Normal.RegionInsertion.ScalarExtraction
import TNLean.PEPS.FundamentalTheorem.Normal.RegionInsertion.GaugeInjectivityBoundaryCoupling
import TNLean.PEPS.FundamentalTheorem.Injective.FundamentalTheorem

/-!
# The absorbed gauge family and per-vertex scalar of the general normal PEPS comparison

This file first builds, from the general normal PEPS blocking hypotheses on an
arbitrary finite simple graph (arXiv:1804.04964, Section 3, theorem labelled
`normal`, lines 1576--1583 of `Papers/1804.04964/paper_normal.tex`), a single
per-edge gauge family `X` with the bare-edge absorbed equality at *every* edge
(`exists_absorbingGauge_of_pairBlockingDatum`,
`exists_normalAbsorbedGaugeFamily`):

> `edgeInsertedCoeff A e σ N = edgeInsertedCoeff (applyGauge B X) e σ (reindex N)`.

It then performs the one-site comparison at every vertex `v`: the two
one-site-different injective regions of the blocking hypotheses, compared
against the gauge-absorbed second tensor through the bare-edge absorbed
equality, produce a nonzero scalar `λ_v` with

> `A_v = λ_v · (gauge action of B at v)`.

The comparison pair is `R = withoutSite v` and `insert v R = withSite v`; each
member yields a region-block scalar proportionality
(`twoBlockProportional_of_edgeAbsorbed`), and the inserted-site scalar
extraction (`component_eq_gaugeVertex_of_twoBlockProportional`) divides the two
proportionality scalars into `λ_v`.

When a comparison region has no crossing edges, the shared boundary has one
configuration. Equality of the closed states then fixes the product of the
two blocked coefficients. Injectivity makes each factor nonzero as a vector,
so the two corresponding blocks are proportional. This also covers cuts
formed by unions of connected components.

**Single crossing edge (the source's chain blocking):** in
`exists_absorbingGauge_of_pairBlockingDatum` and
`exists_normalAbsorbedGaugeFamily`, the hypothesis that the distinguished edge
`e` is the *only* edge between the red and blue blocks is the chain structure
carried by the source phrase "blocked into three partite injective MPS *around
every edge*" (arXiv:1804.04964, lines 981--1009 and 1475--1498 of
`Papers/1804.04964/paper_normal.tex`), not an added restriction; the reading is
recorded in `docs/paper-gaps/peps_normal_ft_section3_route.tex`.

## References

* [Molnár, Garre-Rubio, Pérez-García, Schuch, Cirac, *Normal projected
  entangled pair states generating the same state*, arXiv:1804.04964,
  Section 3, theorem labelled `normal`, lines 1576--1583 of
  `Papers/1804.04964/paper_normal.tex`](https://arxiv.org/abs/1804.04964)
-/

open ManyBody (Edge)

open scoped BigOperators Matrix

namespace TNLean
namespace PEPS

-- Comparing `(applyGauge B X).bondDim` with `B.bondDim` must not unfold the site tensors.
attribute [local irreducible] gaugeVertex

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}

/-! ### The absorbed gauge family of a general normal PEPS blocking -/

open scoped Classical in
/-- **The absorbing gauge at an edge of a shared blocking datum.**

A one-edge blocking datum over the pair predicate of two tensors, whose
distinguished edge is the single red-to-blue crossing, admits an invertible
matrix `Ze` such that every per-edge gauge family `X` with `X e = Ze` satisfies
the bare-edge absorbed equality at `e` against `applyGauge B X`: inserting `N`
on `A`'s edge `e` matches inserting the reindexed `N` on `applyGauge B X`'s
edge `e`, for every global physical configuration.

The per-edge gauge comes from the coherent-frame engine
(`exists_regionEdgeGauge_of_blockingData`) fed the two single-tensor
projections of the shared datum; `Ze` is the orientation-adapted absorbing
gauge of the engine gauge (`absorbedBoundaryGauge`), and the conversion is
`edgeAbsorbed_of_conjIdentity`.

Source: arXiv:1804.04964, Section 3, Lemma `inj_isomorph` applied around an
edge, lines 1449--1544 of `Papers/1804.04964/paper_normal.tex`. -/
theorem exists_absorbingGauge_of_pairBlockingDatum
    (A B : Tensor G d) {e : Edge G}
    (D : NormalEdgeBlockingData
      (regionInjectivityDataPair (regionInjectivityDataOf (G := G) A)
        (regionInjectivityDataOf (G := G) B)) G e)
    (hsingle : ∀ g : Edge G, IsCrossingEdge (G := G) A D.red D.blue g ↔ g = e)
    (hbond : A.bondDim = B.bondDim) (hAB : SameState A B) (hd : 0 < d)
    (hposA : ∀ g : Edge G, 0 < A.bondDim g)
    (hposB : ∀ g : Edge G, 0 < B.bondDim g) :
    ∃ Ze : GL (Fin (B.bondDim e)) ℂ,
      ∀ X : (g : Edge G) → GL (Fin (B.bondDim g)) ℂ,
        X e = Ze →
        ∀ (σ : V → Fin d) (N : Matrix (Fin (A.bondDim e)) (Fin (A.bondDim e)) ℂ),
          edgeInsertedCoeff (G := G) A e σ N =
            edgeInsertedCoeff (G := G) (applyGauge B X) e σ
              (Matrix.reindexAlgEquiv ℂ ℂ (finCongr (congr_fun hbond e)) N) := by
  classical
  let DA := D.pairLeft
  let DB := D.pairRight
  have hred : DA.red = DB.red := rfl
  have hblue : DA.blue = DB.blue := rfl
  have hcompl : DA.complement = DB.complement := rfl
  have hRB : RegionBlockedTensorInjective (G := G) B DA.red :=
    regionBlockedTensorInjective_red DB
  have hCB : RegionBlockedTensorInjective (G := G) B (Finset.univ \ DA.red) :=
    regionBlockedTensorInjective_host DB hposB
  obtain ⟨htransferAB, htransferBA, hmul, hEdge, Z, hZ⟩ :=
    exists_regionEdgeGauge_of_blockingData (A := A) (B := B) (e := e) DA DB
      hred hblue hcompl hbond hAB hd hposA hposB hsingle hRB hCB
  have hEeq : hEdge = congr_fun hbond e := Subsingleton.elim _ _
  subst hEeq
  set f := singleBoundaryEdge (G := G) A DA.red DA.blue e hsingle with hfdef
  have hcoeff : ∀ (M : Matrix (Fin (A.bondDim e)) (Fin (A.bondDim e)) ℂ)
      (σ : RegionPhysicalConfig (V := V) (d := d) DA.red)
      (τ : RegionPhysicalConfig (V := V) (d := d) (Finset.univ \ DA.red)),
      regionInsertedCoeff (G := G) A DA.red f M σ τ =
        regionInsertedCoeff (G := G) B DA.red f
          ((Z : Matrix (Fin (B.bondDim e)) (Fin (B.bondDim e)) ℂ) *
              Matrix.reindexAlgEquiv ℂ ℂ (finCongr (congr_fun hbond e)) M *
            (↑Z⁻¹ : Matrix (Fin (B.bondDim e)) (Fin (B.bondDim e)) ℂ)) σ τ := by
    intro M σ τ
    have hfwd := (regionInsertionTransfer_of_coeffTransfer A B DA.red f
      hRB hCB hAB hposB hbond htransferAB htransferBA hmul).fwd_coeff M σ τ
    rw [hZ M] at hfwd
    exact hfwd
  refine ⟨absorbedBoundaryGauge (G := G) B DA.red f Z, fun X hXe σ N => ?_⟩
  exact edgeAbsorbed_of_conjIdentity A B DA.red f hbond Z X hXe hposA
    (fun M σ' τ' => hcoeff M σ' τ') σ N

open scoped Classical in
/-- **The absorbed gauge family of the general normal blocking hypotheses.**

For two tensors on a finite simple graph satisfying the general normal PEPS
blocking hypotheses over the pair predicate, with each distinguished edge the
single red-to-blue crossing of its frame, matched bond dimensions, the same
state, and positive bonds, there is a per-edge gauge family `X` over the second
tensor's bonds with the bare-edge absorbed equality at every edge.

The family is built edge by edge from
`exists_absorbingGauge_of_pairBlockingDatum`; the bare-edge identity at an edge
constrains only the family's value there, so the choices need no compatibility.

**Single crossing edge (the source's chain blocking):** the single-crossing
condition `hsingle` is the formal content of blocking *around* each edge — the
distinguished edge is the entire bond between the first two parties of the
chain (arXiv:1804.04964, lines 981--1009 and 1475--1498 of
`Papers/1804.04964/paper_normal.tex`); see the module docstring and
`docs/paper-gaps/peps_normal_ft_section3_route.tex`.

Source: arXiv:1804.04964, Section 3, theorem labelled `normal`, lines
1576--1583, via the proof of Theorem 3, lines 1449--1544 of
`Papers/1804.04964/paper_normal.tex`. -/
theorem exists_normalAbsorbedGaugeFamily
    (A B : Tensor G d)
    (h : NormalPEPSBlockingHypotheses
      (regionInjectivityDataPair (regionInjectivityDataOf (G := G) A)
        (regionInjectivityDataOf (G := G) B)) G)
    (hsingle : ∀ e g : Edge G,
      IsCrossingEdge (G := G) A (h.edgeBlocking.red e) (h.edgeBlocking.blue e) g ↔ g = e)
    (hbond : A.bondDim = B.bondDim) (hAB : SameState A B) (hd : 0 < d)
    (hposA : ∀ g : Edge G, 0 < A.bondDim g)
    (hposB : ∀ g : Edge G, 0 < B.bondDim g) :
    ∃ X : (e : Edge G) → GL (Fin (B.bondDim e)) ℂ,
      ∀ (e : Edge G) (σ : V → Fin d)
        (N : Matrix (Fin (A.bondDim e)) (Fin (A.bondDim e)) ℂ),
        edgeInsertedCoeff (G := G) A e σ N =
          edgeInsertedCoeff (G := G) (applyGauge B X) e σ
            (Matrix.reindexAlgEquiv ℂ ℂ (finCongr (congr_fun hbond e)) N) := by
  classical
  have hsel : ∀ e : Edge G, ∃ Ze : GL (Fin (B.bondDim e)) ℂ,
      ∀ X : (g : Edge G) → GL (Fin (B.bondDim g)) ℂ,
        X e = Ze →
        ∀ (σ : V → Fin d) (N : Matrix (Fin (A.bondDim e)) (Fin (A.bondDim e)) ℂ),
          edgeInsertedCoeff (G := G) A e σ N =
            edgeInsertedCoeff (G := G) (applyGauge B X) e σ
              (Matrix.reindexAlgEquiv ℂ ℂ (finCongr (congr_fun hbond e)) N) :=
    fun e => exists_absorbingGauge_of_pairBlockingDatum A B
      (h.edgeBlocking.blockingData e) (hsingle e) hbond hAB hd hposA hposB
  choose X hX using hsel
  exact ⟨X, fun e σ N => hX e X rfl σ N⟩

/-! ### The two degenerate comparison regions

The empty region and the full vertex set have no boundary edges, so their
blocked tensors are a counting constant and the closed state coefficient
respectively; in both cases the comparison proportionality holds with
scalar `1`. -/

/-- The blocked weight of the empty region is the number of global virtual
configurations: there are no boundary edges, no vertices, and every global
virtual configuration contributes the empty product.

Source: arXiv:1804.04964, Section 3, proof of Theorem 3, lines 1519--1571 of
`Papers/1804.04964/paper_normal.tex` (the degenerate end of the one-site
comparison pair). -/
theorem regionBlockedWeight_empty (A : Tensor G d)
    (μ : RegionBoundaryConfig (G := G) A (∅ : Finset V))
    (τ : RegionPhysicalConfig (V := V) (d := d) (∅ : Finset V)) :
    regionBlockedWeight (G := G) A ∅ μ τ = (Fintype.card (VirtualConfig A) : ℂ) := by
  classical
  have hbdry : IsEmpty {f : Edge G // ManyBody.IsRegionBoundaryEdge (G := G) (∅ : Finset V) f} := by
    refine ⟨fun f => ?_⟩
    rcases f.property with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact absurd h1 (Finset.notMem_empty _)
    · exact absurd h2 (Finset.notMem_empty _)
  have hvert : IsEmpty {w : V // w ∈ (∅ : Finset V)} :=
    ⟨fun w => absurd w.property (Finset.notMem_empty _)⟩
  unfold regionBlockedWeight
  have hfilter : (Finset.univ.filter
      (fun ζ : VirtualConfig A => regionBoundaryLabel (G := G) A ∅ ζ = μ)) =
        Finset.univ :=
    Finset.filter_true_of_mem (fun ζ _ => funext fun f => hbdry.elim f)
  rw [hfilter, Finset.sum_congr rfl (fun ζ _ => Finset.prod_of_isEmpty _),
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]

/-- **The empty-region comparison proportionality.**  Over the empty region the
blocked tensors of `A` and of any reindexed tensor with `A`'s bond dimensions
are both the counting constant of the global virtual configurations, so they
are proportional with scalar `1`.

Source: arXiv:1804.04964, Section 3, theorem labelled `normal`, lines
1576--1583 of `Papers/1804.04964/paper_normal.tex` (the comparison pair at a
site whose smaller region is empty). -/
theorem twoBlockScalarProportional_one_of_empty (A C : Tensor G d)
    (hbd : A.bondDim = C.bondDim) :
    TwoBlockScalarProportional (regionTwoBlock (G := G) A (∅ : Finset V))
      (regionTwoBlock (G := G) (reindexTensor (G := G) C hbd) (∅ : Finset V)) 1 := by
  intro η μ σ
  let μC : RegionBoundaryConfig (G := G) (reindexTensor (G := G) C hbd) (∅ : Finset V) :=
    fun f => μ f
  change regionBlockedWeight (G := G) A ∅ μ σ =
    1 * regionBlockedWeight (G := G) (reindexTensor (G := G) C hbd) ∅ μC σ
  rw [one_mul, regionBlockedWeight_empty, regionBlockedWeight_empty]
  rfl

/-- **The full-region comparison proportionality.**  Over the full vertex set
the blocked tensor of `A` is the closed state coefficient and the blocked
tensor of the reindexed gauge-absorbed second tensor is the second state's
coefficient, so `SameState` gives the proportionality with scalar `1`.

Source: arXiv:1804.04964, Section 3, theorem labelled `normal`, lines
1576--1583 of `Papers/1804.04964/paper_normal.tex` (the comparison pair at a
site whose larger region is the full lattice). -/
theorem twoBlockScalarProportional_one_of_univ (A B : Tensor G d)
    (hbond : A.bondDim = B.bondDim)
    (X : (e : Edge G) → GL (Fin (B.bondDim e)) ℂ) (hAB : SameState A B) :
    TwoBlockScalarProportional
      (regionTwoBlock (G := G) A (Finset.univ : Finset V))
      (regionTwoBlock (G := G) (reindexTensor (G := G) (applyGauge B X) hbond)
        (Finset.univ : Finset V)) 1 := by
  intro η μ τ
  let C := reindexTensor (G := G) (applyGauge B X) hbond
  let μC : RegionBoundaryConfig (G := G) C (Finset.univ : Finset V) := fun f => μ f
  change regionBlockedWeight (G := G) A Finset.univ μ τ =
    1 * regionBlockedWeight (G := G) C Finset.univ μC τ
  rw [one_mul, regionBlockedWeight_univ, regionBlockedWeight_univ]
  change stateCoeff A _ = stateCoeff (reindexTensor (G := G) (applyGauge B X) hbond) _
  rw [stateCoeff_reindexTensor (applyGauge B X) hbond, applyGauge_stateCoeff]
  exact hAB _

/-! ### The per-vertex scalar from the one-site comparison -/

open scoped Classical in
/-- If a cut has no crossing edges, the two injective blocks have a
one-dimensional shared boundary. Equality of the closed states gives equality
of their separated products, so the first blocks are proportional.

This is the case of the comparison at arXiv:1804.04964, lines 1519–1544, in
which the comparison region is a union of connected components. See
`docs/paper-gaps/peps_normal_ft_section3_route.tex`. -/
theorem twoBlockProportional_of_noBoundary (A B : Tensor G d) (R : Finset V)
    (hbd : A.bondDim = B.bondDim) (hAB : SameState A B)
    [IsEmpty {f : Edge G // ManyBody.IsRegionBoundaryEdge (G := G) R f}]
    (hR : RegionBlockedTensorInjective (G := G) A R)
    (hC : RegionBlockedTensorInjective (G := G) A (Finset.univ \ R)) :
    ∃ c : ℂ, c ≠ 0 ∧ TwoBlockScalarProportional.{_, _, 0, _}
      (regionTwoBlock (G := G) A R)
      (regionTwoBlock (G := G) (reindexTensor (G := G) B hbd) R) c := by
  classical
  let C := reindexTensor B hbd
  have hc : SameState A C := fun σ ↦
    (hAB σ).trans (stateCoeff_reindexTensor B hbd σ).symm
  let b₀ : RegionBoundaryConfig (G := G) A R := fun f ↦ isEmptyElim f
  let : Nonempty (RegionBoundaryConfig (G := G) A R) := ⟨b₀⟩
  let : Subsingleton (RegionBoundaryConfig (G := G) A R) :=
    ⟨fun f g ↦ funext fun x ↦ isEmptyElim x⟩
  have hm := twoBlockReciprocalScalarProportional_of_pointwise_mul_eq
    (External₁ := PUnit.{1}) (External₂ := PUnit.{1})
    (regionTwoBlock (G := G) A R) (regionTwoBlock (G := G) C R)
    (regionComplementTwoBlock (G := G) A R) (regionComplementTwoBlock (G := G) C R)
    (isTwoBlockInjective_regionTwoBlock (G := G) A R hR)
    (isTwoBlockInjective_regionComplementTwoBlock (G := G) A R hC)
  obtain ⟨c, hcne, hproj, -⟩ := hm (by
    intro η ξ μ ν σ τ
    have hν : ν = μ := Subsingleton.elim _ _
    subst ν
    change regionBlockedWeight (G := G) A R μ σ *
        regionBlockedWeight (G := G) A (Finset.univ \ R)
          (regionComplementBoundaryConfig (G := G) A R μ) τ =
      regionBlockedWeight (G := G) C R μ σ *
        regionBlockedWeight (G := G) C (Finset.univ \ R)
          (regionComplementBoundaryConfig (G := G) C R μ) τ
    have sA := sum_regionBlockedWeight_mul_complement (G := G) A R σ τ
    have sC := sum_regionBlockedWeight_mul_complement (G := G) C R σ τ
    have hs (f : RegionBoundaryConfig (G := G) A R → ℂ) : (∑ ν, f ν) = f μ :=
      Finset.sum_eq_single_of_mem μ (Finset.mem_univ _)
        (fun ν _ hν ↦ (hν (Subsingleton.elim ν μ)).elim)
    rw [hs] at sA
    have hsC : _ = _ := hs (fun ν ↦ regionBlockedWeight (G := G) C R ν σ *
      regionBlockedWeight (G := G) C (Finset.univ \ R)
        (regionComplementBoundaryConfig (G := G) C R ν) τ)
    calc
      _ = regionInteriorBondProd (G := G) A R • stateCoeff A (assembleRegionσ R σ τ) := sA
      _ = regionInteriorBondProd (G := G) C R • stateCoeff C (assembleRegionσ R σ τ) := by
        rw [hc (assembleRegionσ R σ τ)]
        rfl
      _ = _ := sC.symm.trans hsC)
  exact ⟨c, hcne, hproj⟩

open scoped Classical in
/-- The two comparison regions differing at one site determine a nonzero
scalar relating the local tensors after gauge absorption. A cut with a
crossing edge uses the corresponding edge insertions. For a cut without
crossing edges, equality of the closed states gives the necessary separated
product equality.

Source: arXiv:1804.04964, theorem labelled `normal`, lines 1576–1583, via
the one-site comparison in the proof of Theorem 3, lines 1519–1571. -/
theorem exists_normalPerVertexScalar
    (A B : Tensor G d)
    (h : NormalPEPSBlockingHypotheses
      (regionInjectivityDataPair (regionInjectivityDataOf (G := G) A)
        (regionInjectivityDataOf (G := G) B)) G)
    (hbond : A.bondDim = B.bondDim) (hAB : SameState A B)
    (hposA : ∀ g : Edge G, 0 < A.bondDim g)
    (X : (e : Edge G) → GL (Fin (B.bondDim e)) ℂ)
    (hedge : ∀ (e : Edge G) (σ : V → Fin d)
        (N : Matrix (Fin (A.bondDim e)) (Fin (A.bondDim e)) ℂ),
      edgeInsertedCoeff (G := G) A e σ N =
        edgeInsertedCoeff (G := G) (applyGauge B X) e σ
          (Matrix.reindexAlgEquiv ℂ ℂ (finCongr (congr_fun hbond e)) N))
    (v : V) :
    ∃ lam : ℂ, lam ≠ 0 ∧
      ∀ (η : (ie : IncidentEdge G v) → Fin (A.bondDim ie.val)) (σ : Fin d),
        A.component v η σ =
          lam * gaugeVertex B X v
            (fun ie => Fin.cast (congr_fun hbond ie.val) (η ie)) σ := by
  classical
  have hvR : v ∉ h.oneSiteSeparation.withoutSite v :=
    h.oneSiteSeparation.site_notMem_withoutSite v
  have hSins : h.oneSiteSeparation.withSite v =
      insert v (h.oneSiteSeparation.withoutSite v) :=
    h.oneSiteSeparation.withSite_eq_insert v
  -- Blocked-tensor injectivity of the comparison pair for `A`.
  have hRA : RegionBlockedTensorInjective (G := G) A
      (h.oneSiteSeparation.withoutSite v) :=
    (h.oneSiteSeparation.withoutSite_injective v).1
  have hCA : RegionBlockedTensorInjective (G := G) A
      (Finset.univ \ h.oneSiteSeparation.withoutSite v) :=
    (h.oneSiteSeparation.withoutSite_complement_injective v).1
  have hSA : RegionBlockedTensorInjective (G := G) A
      (insert v (h.oneSiteSeparation.withoutSite v)) := by
    have hi := (h.oneSiteSeparation.withSite_injective v).1
    rw [regionInjectivityDataOf_isInjective] at hi
    rwa [hSins] at hi
  have hCSA : RegionBlockedTensorInjective (G := G) A
      (Finset.univ \ insert v (h.oneSiteSeparation.withoutSite v)) := by
    have hi := (h.oneSiteSeparation.withSite_complement_injective v).1
    rw [regionInjectivityDataOf_isInjective] at hi
    rwa [hSins] at hi
  -- Blocked-tensor injectivity of the comparison pair for the reindexed
  -- gauge-absorbed second tensor.
  have hgauge : ∀ R : Finset V, RegionBlockedTensorInjective (G := G) B R →
      RegionBlockedTensorInjective (G := G)
        (reindexTensor (G := G) (applyGauge B X) hbond) R :=
    fun R hi => regionBlockedTensorInjective_reindexTensor (applyGauge B X) hbond R
      (regionBlockedTensorInjective_applyGauge B X R hi)
  have hRC : RegionBlockedTensorInjective (G := G)
      (reindexTensor (G := G) (applyGauge B X) hbond)
      (h.oneSiteSeparation.withoutSite v) := by
    refine hgauge _ ?_
    have hi := (h.oneSiteSeparation.withoutSite_injective v).2
    rwa [regionInjectivityDataOf_isInjective] at hi
  have hCC : RegionBlockedTensorInjective (G := G)
      (reindexTensor (G := G) (applyGauge B X) hbond)
      (Finset.univ \ h.oneSiteSeparation.withoutSite v) := by
    refine hgauge _ ?_
    have hi := (h.oneSiteSeparation.withoutSite_complement_injective v).2
    rwa [regionInjectivityDataOf_isInjective] at hi
  have hSC : RegionBlockedTensorInjective (G := G)
      (reindexTensor (G := G) (applyGauge B X) hbond)
      (insert v (h.oneSiteSeparation.withoutSite v)) := by
    refine hgauge _ ?_
    have hi := (h.oneSiteSeparation.withSite_injective v).2
    rw [regionInjectivityDataOf_isInjective] at hi
    rwa [hSins] at hi
  have hCSC : RegionBlockedTensorInjective (G := G)
      (reindexTensor (G := G) (applyGauge B X) hbond)
      (Finset.univ \ insert v (h.oneSiteSeparation.withoutSite v)) := by
    refine hgauge _ ?_
    have hi := (h.oneSiteSeparation.withSite_complement_injective v).2
    rw [regionInjectivityDataOf_isInjective] at hi
    rwa [hSins] at hi
  have hprop (R : Finset V)
      (hR : RegionBlockedTensorInjective (G := G) A R)
      (hC : RegionBlockedTensorInjective (G := G) A (Finset.univ \ R))
      (hR' : RegionBlockedTensorInjective (G := G)
        (reindexTensor (G := G) (applyGauge B X) hbond) R)
      (hC' : RegionBlockedTensorInjective (G := G)
        (reindexTensor (G := G) (applyGauge B X) hbond) (Finset.univ \ R)) :
      ∃ c : ℂ, c ≠ 0 ∧ TwoBlockScalarProportional.{_, _, 0, _}
        (regionTwoBlock (G := G) A R)
        (regionTwoBlock (G := G) (reindexTensor (G := G) (applyGauge B X) hbond) R) c := by
    rcases isEmpty_or_nonempty {f : Edge G // ManyBody.IsRegionBoundaryEdge (G := G) R f}
      with hempty | hboundary
    · have hstate : SameState A (applyGauge B X) := fun σ ↦
        (hAB σ).trans (applyGauge_stateCoeff B X σ).symm
      exact twoBlockProportional_of_noBoundary A (applyGauge B X) R hbond hstate hR hC
    · exact twoBlockProportional_of_edgeAbsorbed A B hbond X R hR hC hR' hC' hedge
  obtain ⟨cR, hcR0, hcRprop⟩ := hprop _ hRA hCA hRC hCC
  obtain ⟨cS, hcS0, hcSprop⟩ := hprop _ hSA hCSA hSC hCSC
  exact ⟨cS / cR, div_ne_zero hcS0 hcR0,
    component_eq_gaugeVertex_of_twoBlockProportional A B
      (h.oneSiteSeparation.withoutSite v) hvR hbond X cR cS hcR0 hposA
      hRC hcRprop hcSprop⟩

end PEPS
end TNLean
