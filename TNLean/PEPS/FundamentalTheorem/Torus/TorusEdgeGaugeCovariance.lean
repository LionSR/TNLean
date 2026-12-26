/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TNLean.PEPS.FundamentalTheorem.Normal.RegionInsertion.Insertion
public import TNLean.PEPS.Tensor.Network.IsoTransport
import TNLean.PEPS.FundamentalTheorem.Normal.RegionTransportInsertion
import TNLean.PEPS.FundamentalTheorem.Injective.EdgeGaugeMatrix

/-!
# Conjugation covariance of the per-edge gauge on the torus

The per-edge gauges produced by the edge blocking are determined, as conjugation maps, by the
coefficient identities they realize.  This file supplies that algebraic determinacy.

Two invertible matrices `Z` and `Z'` on the same boundary edge `f` of a region `R`, each
realizing the region-insertion coefficient identity of `A` through `B` by conjugation
(`regionInsertedCoeff A R f M = regionInsertedCoeff B R f (conj_Z M)`), induce the *same*
conjugation map (`gaugeConj_eq_of_coeffIdentities`): the region-insertion transfer map is
determined by the coefficient identity (`regionInsertedCoeff_transferMap_unique`), and both
conjugations realize it.  The reindexing algebra equivalence turns a transported gauge
`glReindex h Z` into conjugation by the reindexed matrix.

These two facts turn the geometric translation covariance of the coefficient identity
(`regionInsertedCoeff_translate_coeffIdentity`) into the conjugation form used by the
witness transport of the translation-covariant absorbed family.

The torus assembly uses the coefficient identity at one horizontal and one vertical reference edge
(`HasConjugateEdgeInsertion`). `HasConjugateEdgeInsertion.of_transport` carries it from the image of
a tensor pair under a graph isomorphism back to the pair.

## References

* [Molnár, Garre-Rubio, Pérez-García, Schuch, Cirac, *Normal projected entangled pair states
  generating the same state*, arXiv:1804.04964, Section 4, proof of Theorem 3, lines
  1407--1572 of `Papers/1804.04964/paper_normal.tex`](https://arxiv.org/abs/1804.04964)
-/

@[expose] public section

/-!
## The conjugation coefficient identity at an edge

A graph isomorphism carries blocked regions, physical configurations and inserted matrices
by reindexing. Hence a coefficient identity for the transported tensor pair determines a
coefficient identity for the original pair. The first stored endpoint belongs to the pulled
back region whenever it is carried to the first stored endpoint of the image edge.

Source: arXiv:1804.04964, the exchange of horizontal and vertical directions at lines
2368--2444 of `Papers/1804.04964/paper_normal.tex`.
-/

open ManyBody (Edge)

open scoped Matrix
namespace TNLean.PEPS
variable {V W : Type*} [Fintype V] [LinearOrder V] [Fintype W] [LinearOrder W]
variable {G : SimpleGraph V} {G' : SimpleGraph W}
variable [DecidableRel G.Adj] [DecidableRel G'.Adj] {d : ℕ}

/-- Inserting a matrix on the edge `e` of `A` is inserting a conjugate of it on the edge `e` of `B`:
the bond dimensions at `e` agree and there are an invertible matrix `Z` and a region `R`, which
contains the first stored endpoint of `e` and not the second, such that inserting `M` into `A` and
`Z M Z⁻¹` into `B` gives the same coefficients on `R` and its complement.

Source: arXiv:1804.04964, Section 3, Lemma `inj_isomorph`, lines 377--457 of
`Papers/1804.04964/paper_normal.tex`. -/
def HasConjugateEdgeInsertion (A B : Tensor G d) (e : Edge G) : Prop :=
  ∃ (hE : A.bondDim e = B.bondDim e) (Z : GL (Fin (B.bondDim e)) ℂ) (R : Finset V)
    (hR : ManyBody.IsRegionBoundaryEdge R e), e.val.1 ∈ R ∧
    ∀ (M : Matrix (Fin (A.bondDim e)) (Fin (A.bondDim e)) ℂ)
      (σ : RegionPhysicalConfig (V := V) (d := d) R)
      (τ : RegionPhysicalConfig (V := V) (d := d) (Finset.univ \ R)),
      regionInsertedCoeff A R ⟨e, hR⟩ M σ τ = regionInsertedCoeff B R ⟨e, hR⟩
        ((Z : Matrix (Fin (B.bondDim e)) (Fin (B.bondDim e)) ℂ) *
          Matrix.reindexAlgEquiv ℂ ℂ (finCongr hE) M *
          (↑Z⁻¹ : Matrix (Fin (B.bondDim e)) (Fin (B.bondDim e)) ℂ)) σ τ

private theorem regionInsertedCoeff_transport_pullback_conj
    {A B : Tensor G d} (φ : G ≃g G') (R : Finset V)
    (f : {e : Edge G // ManyBody.IsRegionBoundaryEdge R e})
    (hE : A.bondDim f.val = B.bondDim f.val)
    (hE' : (A.transport φ).bondDim (boundaryEdgeMap φ R f).val =
      (B.transport φ).bondDim (boundaryEdgeMap φ R f).val)
    (Z : GL (Fin ((B.transport φ).bondDim (boundaryEdgeMap φ R f).val)) ℂ)
    (hid : ∀ (M : Matrix (Fin ((A.transport φ).bondDim (boundaryEdgeMap φ R f).val))
        (Fin ((A.transport φ).bondDim (boundaryEdgeMap φ R f).val)) ℂ)
      (σ : RegionPhysicalConfig (V := W) (d := d) (Region.map φ R))
      (τ : RegionPhysicalConfig (V := W) (d := d) (Finset.univ \ Region.map φ R)),
      regionInsertedCoeff (A.transport φ) (Region.map φ R) (boundaryEdgeMap φ R f) M σ τ =
        regionInsertedCoeff (B.transport φ) (Region.map φ R) (boundaryEdgeMap φ R f)
          ((Z : Matrix (Fin ((B.transport φ).bondDim (boundaryEdgeMap φ R f).val))
            (Fin ((B.transport φ).bondDim (boundaryEdgeMap φ R f).val)) ℂ) *
            Matrix.reindexAlgEquiv ℂ ℂ (finCongr hE') M *
            (↑Z⁻¹ : Matrix (Fin ((B.transport φ).bondDim (boundaryEdgeMap φ R f).val))
              (Fin ((B.transport φ).bondDim (boundaryEdgeMap φ R f).val)) ℂ)) σ τ)
    (M : Matrix (Fin (A.bondDim f.val)) (Fin (A.bondDim f.val)) ℂ)
    (σ : RegionPhysicalConfig (V := V) (d := d) R)
    (τ : RegionPhysicalConfig (V := V) (d := d) (Finset.univ \ R)) :
    regionInsertedCoeff A R f M σ τ = regionInsertedCoeff B R f
      ((↑(glReindex (transport_bondDim_boundaryEdgeMap B φ R f) Z) :
        Matrix (Fin (B.bondDim f.val)) (Fin (B.bondDim f.val)) ℂ) *
        Matrix.reindexAlgEquiv ℂ ℂ (finCongr hE) M *
        (↑(glReindex (transport_bondDim_boundaryEdgeMap B φ R f) Z)⁻¹ :
          Matrix (Fin (B.bondDim f.val)) (Fin (B.bondDim f.val)) ℂ)) σ τ := by
  have h := hid (Matrix.reindexAlgEquiv ℂ ℂ
      (finCongr (transport_bondDim_boundaryEdgeMap A φ R f).symm) M)
    (regionPhysicalConfigMap φ R σ)
    (regionPhysicalConfigCongr (d := d) (Region_map_compl φ R)
      (regionPhysicalConfigMap φ (Finset.univ \ R) τ))
  rw [regionInsertedCoeff_transport A φ R f, regionInsertedCoeff_transport B φ R f] at h
  convert h using 1
  · congr 1
  · congr 1
    rw [map_mul, map_mul, glReindex_coe,
      show (glReindex (transport_bondDim_boundaryEdgeMap B φ R f) Z)⁻¹ =
        glReindex (transport_bondDim_boundaryEdgeMap B φ R f) Z⁻¹ from
        (map_inv (glReindex (transport_bondDim_boundaryEdgeMap B φ R f)) Z).symm,
      glReindex_coe]
    congr 1

/-- The conjugation coefficient identity is pulled back along a graph isomorphism that carries the
first stored endpoint of the edge to the first stored endpoint of its image. The region is the
inverse image and the matrix is reindexed to the original bond.

Source: arXiv:1804.04964, the exchange of the two directions in the two-dimensional argument,
lines 2368--2444 of `Papers/1804.04964/paper_normal.tex`. -/
theorem HasConjugateEdgeInsertion.of_transport {A B : Tensor G d} (φ : G ≃g G') {e : Edge G}
    (h : HasConjugateEdgeInsertion (A.transport φ) (B.transport φ) (ManyBody.Edge.map φ e))
    (hfirst : φ e.val.1 = (ManyBody.Edge.map φ e).val.1) :
    HasConjugateEdgeInsertion A B e := by
  obtain ⟨hE', Z, R', hR', hmem, hid⟩ := h
  obtain ⟨R, rfl⟩ : ∃ R, Region.map φ R = R' := by
    refine ⟨Region.map φ.symm R', ?_⟩
    ext v
    rw [mem_Region_map, mem_Region_map]
    exact iff_of_eq (congrArg (· ∈ R') (φ.apply_symm_apply v))
  have hR : ManyBody.IsRegionBoundaryEdge R e := (isRegionBoundaryEdge_map φ R e).mp hR'
  have hE : A.bondDim e = B.bondDim e := by
    simpa only [Tensor.transport_bondDim, ManyBody.Edge.map_symm_map] using hE'
  refine ⟨hE, glReindex (transport_bondDim_boundaryEdgeMap B φ R ⟨e, hR⟩) Z, R, hR, ?_,
    regionInsertedCoeff_transport_pullback_conj φ R ⟨e, hR⟩ hE hE' Z hid⟩
  rw [← hfirst, mem_Region_map] at hmem
  rwa [← φ.symm_apply_apply e.val.1]

end TNLean.PEPS
