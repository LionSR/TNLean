/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.ManyBody.Hamiltonian.RectangleInteraction
public import QICLean.ManyBody.Sites.Lattice.NearestNeighborCrossing
public import QICLean.ManyBody.Entropy.Filter.ChainEnergy
public import TNLean.PEPS.Graph.Region.EdgeMapSubgraph
import QICLean.ManyBody.Entropy.Filter.ZeroFloorEnergy
import QICLean.Analysis.Norm.L2OpNormReindex
import QICLean.Spectral.Eigenvalue.GlobalGap

/-!
# Original interaction supports in the integer rectangle

The bijection from original site and forward-edge labels to rectangle sites
and unordered edges preserves their designated supports. The order chosen
for rectangle sites affects only the representative of each unordered edge.

Source: polynomial-PEPS `00-introduction.tex`, `eq:model`, and
`03-patches.tex`, lines 213–336; revision
`adc7f1241b42e322a6451854ab7e4b4c146bf78a`.

## Nearest-neighbor terms of the original square Hamiltonian

The original site and edge terms, replaced by their Hermitian parts and
transported to the integer rectangle, form a nearest-neighbor interaction
family with the same bound and the same total Hamiltonian.

Source: polynomial-PEPS manuscript, `00-introduction.tex`, `eq:model`, and
`03-patches.tex`, lines 213–336; revision
`adc7f1241b42e322a6451854ab7e4b4c146bf78a`.
-/

@[expose] public section

section

open ManyBody (SquareLatticeSiteOrEdge squareLatticeSiteOrEdgeSupport)

namespace TNLean.PEPS.Approximation

/-- Relabelling the original sites and forward edges gives precisely the
nearest-neighbor supports in the integer rectangle.
Source: polynomial-PEPS `eq:model` and `03-patches.tex`, lines 213–336. -/
theorem rectangleSupport_val_eq_nearestNeighborSupport (L : ℕ)
    [LinearOrder ↥(ManyBody.rectangularDomain L L)]
    (i : SquareLatticeSiteOrEdge L L) :
    let e := Equiv.sumCongr (ManyBody.rectangleSiteEquiv L L)
      (ManyBody.Edge.equiv (ManyBody.rectangleGraphIso L L))
    (ManyBody.rectangleSupport i).val = ManyBody.nearestNeighborSupport (e i) := by
  rcases i with v | e <;>
    simp only [ManyBody.rectangleSupport, squareLatticeSiteOrEdgeSupport,
      ManyBody.nearestNeighborSupport, Finset.map_singleton, Finset.map_insert,
      Equiv.toEmbedding_apply, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, Sum.elim_inl,
      Sum.elim_inr, ManyBody.Edge.equiv_apply]
  exact (Finset.coe_injective
    (Finset.coe_pair.trans
      ((Set.pair_eq_pair_iff.mpr
        (ManyBody.Edge.map_endpoints (ManyBody.rectangleGraphIso L L)
          e)).trans Finset.coe_pair.symm))).symm

end TNLean.PEPS.Approximation

end

section

open ManyBody (Edge SquareLatticeSiteOrEdge SquareInteraction)

open scoped BigOperators Matrix.Norms.L2Operator

namespace TNLean.PEPS.Approximation

/-- The original Hamiltonian is a sum of bounded Hermitian terms on the actual
singleton and nearest-neighbor supports in the integer rectangle.
Source: polynomial-PEPS `eq:model` and `03-patches.tex`, lines 213–336. -/
theorem _root_.ManyBody.SquareInteraction.exists_nearestNeighbor_terms {L q : ℕ} {J : ℝ}
    (h : SquareInteraction L q) (hh : h.hamiltonian.IsHermitian) (hhJ : ∀ i, ‖h.term i‖ ≤ J)
    [LinearOrder ↥(ManyBody.rectangularDomain L L)] :
    ∃ T : (↥(ManyBody.rectangularDomain L L) ⊕
        Edge (ManyBody.planeDomainGraph (ManyBody.rectangularDomain L L))) →
        Matrix (↥(ManyBody.rectangularDomain L L) → Fin q)
          (↥(ManyBody.rectangularDomain L L) → Fin q) ℂ,
      (∀ i, ManyBody.IsSupportedOn
        (X := fun _ ↦ Fin q)
        (T i) (ManyBody.nearestNeighborSupport i)) ∧
      (∀ i, (T i).IsHermitian) ∧ (∀ i, ‖T i‖ ≤ J) ∧
      (∑ i, T i) =
        (ManyBody.RectangleInteraction.toPlaneInteraction h.hermitianPart).hamiltonian := by
  let e := Equiv.sumCongr (ManyBody.rectangleSiteEquiv L L)
    (ManyBody.Edge.equiv (ManyBody.rectangleGraphIso L L))
  let cfg := ManyBody.rectangleConfigurationEquiv L L q
  refine ⟨fun i ↦ Matrix.reindex cfg cfg (h.hermitianPart.term (e.symm i)), ?_, ?_, ?_, ?_⟩
  · intro i
    have hi : (ManyBody.rectangleSupport (e.symm i)).val = ManyBody.nearestNeighborSupport i := by
      simpa only [e, Equiv.apply_symm_apply] using
        rectangleSupport_val_eq_nearestNeighborSupport L (e.symm i)
    have hs := ManyBody.reindex_siteConfigurationEquiv_mem_supportedOperators
      (X := fun _ : ManyBody.SquareLatticeVertex L L ↦ Fin q)
      (X' := fun _ : ↥(ManyBody.rectangularDomain L L) ↦ Fin q)
      (ManyBody.rectangleSiteEquiv L L) (fun _ ↦ Equiv.refl (Fin q))
      (D' := (ManyBody.rectangleSupport (e.symm i)).val)
      (fun v ↦ (ManyBody.mem_rectangleSupport_iff (e.symm i) v).symm)
      (h.hermitianPart.mem (e.symm i))
    rw [ManyBody.siteConfigurationEquiv_rectangleSiteEquiv, hi] at hs
    change _ ∈ ManyBody.supportedOperators _ _
    exact hs
  · exact fun i ↦ (h.isHermitian_hermitianPart_term (e.symm i)).reindex cfg
  · exact fun i ↦ (Matrix.l2_opNorm_reindex_equiv cfg (h.hermitianPart.term (e.symm i))).le.trans
      ((h.norm_hermitianPart_term_le (e.symm i)).trans (hhJ (e.symm i)))
  · exact calc
      _ = ∑ j : SquareLatticeSiteOrEdge L L, Matrix.reindex cfg cfg (h.hermitianPart.term j) :=
        e.symm.sum_comp _
      _ = Matrix.reindex cfg cfg (∑ j : SquareLatticeSiteOrEdge L L, h.hermitianPart.term j) :=
        (map_sum (Matrix.reindexAlgEquiv ℂ ℂ cfg) h.hermitianPart.term Finset.univ).symm
      _ = Matrix.reindex cfg cfg h.hamiltonian :=
        congrArg (Matrix.reindex cfg cfg) (h.hamiltonian_hermitianPart hh)
      _ = _ := (h.hamiltonian_toPlaneInteraction_hermitianPart hh).symm

end TNLean.PEPS.Approximation

end

section

open ManyBody (Config Edge IsGapped Qudits SquareInteraction SquareLatticeVertex
  edgeBoundary groundSpace planeDomainGraph)
open Matrix
open scoped BigOperators InnerProductSpace Matrix.Norms.L2Operator

namespace TNLean.PEPS.Approximation

/-- If every nearest-neighbour edge crosses at most one member of `D`, then every site or edge
support of `nearestNeighborSupport` is split by at most one index `j < m`. -/
theorem splitIndices_nearestNeighborSupport_unique {L m : ℕ}
    [LinearOrder ↥(ManyBody.rectangularDomain L L)]
    (D : ℕ → Finset ↥(ManyBody.rectangularDomain L L))
    (hsingle : ∀ e : Edge (ManyBody.planeDomainGraph (ManyBody.rectangularDomain L L)),
      ∀ i j : Fin m,
        s(e.val.1, e.val.2) ∈ edgeBoundary
          (planeDomainGraph (ManyBody.rectangularDomain L L)) (D i) →
        s(e.val.1, e.val.2) ∈ edgeBoundary
          (planeDomainGraph (ManyBody.rectangularDomain L L)) (D j) →
        i = j) :
    ∀ i : ↥(ManyBody.rectangularDomain L L) ⊕
        Edge (ManyBody.planeDomainGraph (ManyBody.rectangularDomain L L)),
      ∀ j ∈ Entropy.splitIndices (ManyBody.nearestNeighborSupport i) D m,
      ∀ k ∈ Entropy.splitIndices (ManyBody.nearestNeighborSupport i) D m, j = k := by
  intro i j hj k hk
  have hc (l : Fin m)
      (hl : l ∈ Entropy.splitIndices (ManyBody.nearestNeighborSupport i) D m) :
      i ∈ ManyBody.crossingTerms ManyBody.nearestNeighborSupport (D l) := by
    simp only [ManyBody.crossingTerms, Finset.mem_filter, Finset.mem_univ, true_and]
    exact Entropy.mem_splitIndices.mp hl
  cases i with
  | inl v => exact False.elim (ManyBody.inl_not_mem_crossingTerms (D j) v (hc j hj))
  | inr e =>
    exact hsingle e j k
      ((ManyBody.inr_mem_crossingTerms_iff (D j) e).mp (hc j hj))
      ((ManyBody.inr_mem_crossingTerms_iff (D k) e).mp (hc k hk))

/-- Rewrites the `InnerConfig` crossing-term energy budget for nearest-neighbour supports on the
`L × L` integer rectangle in terms of the edge boundaries of `D j`. -/
theorem sum_crossingTerms_nearestNeighborSupport_eq {L q m : ℕ} (J : ℝ)
    [LinearOrder ↥(ManyBody.rectangularDomain L L)]
    (D : ℕ → Finset ↥(ManyBody.rectangularDomain L L)) (a : Fin m → ℝ) :
    (∑ j : Fin m, a j ^ 2 *
      ∑ i ∈ ManyBody.crossingTerms ManyBody.nearestNeighborSupport (D j),
        (Fintype.card (ManyBody.InnerConfig
          (fun _ : ↥(ManyBody.rectangularDomain L L) ↦ q)
          (D j) (ManyBody.nearestNeighborSupport i)) : ℝ) ^ 2 * J) =
      (q : ℝ) ^ 2 * J * ∑ j : Fin m,
        a j ^ 2 *
          (edgeBoundary (planeDomainGraph (ManyBody.rectangularDomain L L)) (D j)).card := by
  simp_rw [ManyBody.card_innerConfig]
  simpa only [Finset.prod_const, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe] using
    ManyBody.nearestNeighbor_crossing_budget q J (fun j : Fin m ↦ D j) a

/-- One zero-floor norm maximizer has the sharp physical energy and full-gap
fidelity estimates, simultaneously with nonvanishing and unit normalization.
Only the total original Hamiltonian must be Hermitian. The regions and the
at-most-one-crossing condition are supplied; crossings count unordered edges once.

**Scope restriction (canonical filter coordinates):** The theorem adds no
hypothesis to the companion lemma `exists_maximizer_energy`. The filters here
are QICLean's zero-floor feasible families in canonical integer-domain
coordinates; this coordinate convention, including the empty-square case, is
recorded in `docs/paper-gaps/polypeps_square_zero_floor_optimizer_scope.tex`.
The comparison with the companion code's own filter types is recorded in
https://sirui-lu.com/QICLean/paper-gaps/oai26_zero_floor_energy_scope.pdf.

Source: OpenAI, *Polynomial PEPS approximation of gapped square-grid ground states*,
September 24, 2026, `00-introduction.tex`, `eq:model`, `eq:global-gap`, and companion
`lean/OAI/MathematicalPhysics/PEPSFilters/EnergyOptimizer.lean`,
`exists_maximizer_energy`, lines 62–109, revision
`adc7f1241b42e322a6451854ab7e4b4c146bf78a`. -/
theorem _root_.ManyBody.SquareInteraction.exists_zero_floor_maximizer_energy_fidelity
    {L q m : ℕ} {J E₀ Δ : ℝ} (h : SquareInteraction L q) (hh : h.hamiltonian.IsHermitian)
        (hhJ : ∀ i, ‖h.term i‖ ≤ J)
    [LinearOrder ↥(ManyBody.rectangularDomain L L)]
    {Ω : EuclideanSpace ℂ (Config (Qudits (SquareLatticeVertex L L) q))} (hΩn : ‖Ω‖ = 1)
    (hΩg : IsGapped h.hamiltonian E₀ Δ)
    (hΩs : groundSpace h.hamiltonian E₀ = Submodule.span ℂ {Ω})
    (D : ℕ → Finset ↥(ManyBody.rectangularDomain L L))
    (hD : ∀ i j : Fin m, i ≤ j → D i ⊆ D j)
    (hsingle : ∀ e : Edge (ManyBody.planeDomainGraph (ManyBody.rectangularDomain L L)),
      ∀ i j : Fin m,
        s(e.val.1, e.val.2) ∈
          edgeBoundary (planeDomainGraph (ManyBody.rectangularDomain L L)) (D i) →
        s(e.val.1, e.val.2) ∈
          edgeBoundary (planeDomainGraph (ManyBody.rectangularDomain L L)) (D j) →
        i = j)
    (a : Fin m → ℝ) (ha : ∀ j, 0 < a j) (ha1 : ∀ j, a j ≤ 1) :
    ∃ K : (j : Fin m) → Matrix
        (ManyBody.RegionConfig (fun _ ↦ Fin q) (D j))
        (ManyBody.RegionConfig (fun _ ↦ Fin q) (D j)) ℂ,
      (∀ j : Fin m, Entropy.IsFeasibleFilter 0 (a j) (K j)) ∧
      (∀ K' : (j : Fin m) → Matrix
          (ManyBody.RegionConfig (fun _ ↦ Fin q) (D j))
          (ManyBody.RegionConfig (fun _ ↦ Fin q) (D j)) ℂ,
        (∀ j : Fin m, Entropy.IsFeasibleFilter 0 (a j) (K' j)) →
        ‖toEuclideanLin (Entropy.liftProd (Entropy.chainList D K' fun _ ↦ True))
            (ManyBody.rectangleAreaLawState Ω)‖ ≤
          ‖toEuclideanLin (Entropy.liftProd (Entropy.chainList D K fun _ ↦ True))
            (ManyBody.rectangleAreaLawState Ω)‖) ∧
      let ψ := toEuclideanLin (Entropy.liftProd (Entropy.chainList D K fun _ ↦ True))
        (ManyBody.rectangleAreaLawState Ω)
      let φ := ((‖ψ‖⁻¹ : ℝ) : ℂ) • ψ
      0 < ‖ψ‖ ∧ ‖φ‖ = 1 ∧
        |(⟪φ, toEuclideanLin
            (ManyBody.RectangleInteraction.toPlaneInteraction h.hermitianPart).hamiltonian
              φ⟫_ℂ).re - E₀| ≤
          (q : ℝ) ^ 2 * J * ∑ j : Fin m,
            a j ^ 2 *
              (edgeBoundary (planeDomainGraph (ManyBody.rectangularDomain L L)) (D j)).card ∧
        Δ * (1 - ‖⟪ManyBody.rectangleAreaLawState Ω, φ⟫_ℂ‖ ^ 2) ≤
          (q : ℝ) ^ 2 * J * ∑ j : Fin m,
            a j ^ 2 *
              (edgeBoundary (planeDomainGraph (ManyBody.rectangularDomain L L)) (D j)).card := by
  classical
  obtain ⟨T, hT, hTH, hTJ, hsum⟩ := h.exists_nearestNeighbor_terms hh hhJ
  obtain ⟨hΩ, hgs, hspan⟩ := h.isGapped_toPlaneInteraction_hermitianPart hh hΩn hΩg hΩs
  have hΩ0 : ManyBody.rectangleAreaLawState Ω ≠ 0 := fun h0 ↦ by
    have hnorm := hΩ
    simp [h0] at hnorm
  have hsplit := splitIndices_nearestNeighborSupport_unique D hsingle
  have heig : toEuclideanLin (∑ i, T i) (ManyBody.rectangleAreaLawState Ω) =
      (E₀ : ℂ) • ManyBody.rectangleAreaLawState Ω := by
    rw [hsum]
    exact ManyBody.mem_groundSpace_iff.mp (hspan ▸ Submodule.mem_span_singleton_self _)
  obtain ⟨K, hK, hmax, hpos, hunit, henergy⟩ :=
    Entropy.exists_max_feasible_chain_zero_floor_normalized_abs_energy_sharp
      D hD a ha ha1 hΩ0 T ManyBody.nearestNeighborSupport hT hTH hTJ hsplit heig
  rw [hsum, sum_crossingTerms_nearestNeighborSupport_eq J D a] at henergy
  refine ⟨K, hK, hmax, hpos, hunit, henergy, ?_⟩
  have hgap := Matrix.PosSemidef.gap_le (Ω := ManyBody.rectangleAreaLawState Ω)
    (hgs.posSemidef_sub_smul_one
        (ManyBody.Interaction.isHermitian_hamiltonian
        h.isHermitian_toPlaneInteraction_hermitianPart_term) hΩ hspan)
    (((‖toEuclideanLin (Entropy.liftProd (Entropy.chainList D K fun _ ↦ True))
      (ManyBody.rectangleAreaLawState Ω)‖⁻¹ : ℝ) : ℂ) •
      toEuclideanLin (Entropy.liftProd (Entropy.chainList D K fun _ ↦ True))
        (ManyBody.rectangleAreaLawState Ω))
  rw [hunit, one_pow, mul_one] at hgap
  exact hgap.trans ((le_abs_self _).trans henergy)

end TNLean.PEPS.Approximation

end
