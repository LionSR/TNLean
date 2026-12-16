/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.PEPS.ParentHamiltonian.Torus.Labelled.TorusLabelledFluxDetection
import TNLean.PEPS.ParentHamiltonian.Torus.TorusFluxCollarAvoidance
import TNLean.PEPS.Injectivity.Entropy.TorusSimplyConnectedPhysicalDensity
import TNLean.PEPS.Injectivity.Regular.RegularFluxTwistDensity

/-!
# Vacuum reduced densities of native torus flux strings

This module assembles the native regular-isometric torus vacuum-density theorems
for closed, central open, noncentral open, envelope-contained, and zero-crossing
flux strings:

1. **Incident triviality:** a dual detour avoiding the four-corner forbidden
   plaquettes of a region carries identity native group insertions on every
   bond incident to the region.
2. **Closed flux strings:** every closed dual path (including winding loops) has
   flat bond labels and therefore equals a commuting seam closure up to gauge,
   giving the vacuum normalized reduced density on every connected simply
   connected observation region.
3. **Central open or closed flux strings:** when the computed dual corner collar
   is simply connected and excludes both endpoints, full-support homotopy and
   central Gram invariance give exact (unnormalized and normalized) equality
   with the vacuum reduced matrix.
4. **Noncentral avoiding and open-pair flux strings:** combining the untwisted
   exterior collar component with anchored noncentral tree gauges proves vacuum
   normalized density for arbitrary finite groups and noncentral elements.
5. **Admissible envelopes:** passing to a subregion via the finite-product
   partial trace extends vacuum normalized density to arbitrary (possibly
   disconnected or empty) subregions of an admissible simply connected envelope.
6. **Zero-crossing graph criterion:** retaining physical bonds with zero signed
   crossing count gives a finite, group-independent graph condition implying
   vacuum normalized density without simple connectedness.

Source: SCP10, arXiv:1001.3807v3, Definition 6.13, Theorem 6.9, and Lemma 6.14,
local source lines 1935–1990, 2027–2072, and 2174–2214.

**Scope restriction (regular G-isometry, periods at least three, and explicit
geometric or graph conditions):** Both torus periods are at least three and the
tensor is regular G-isometric. Simple connectedness of the observation region
or its computed dual corner collar, envelope containment, or zero-crossing
boundary connectivity is stated explicitly rather than inferred from endpoint
exclusion alone; global winding states are not equated with the vacuum, and
annular Wilson-loop obstructions remain separate. See
`docs/paper-gaps/scp10_dual_flux_string_deformation.tex`.
-/

open ManyBody (Edge IsRegionBoundaryEdge IsRegionIncidentEdge)

noncomputable section
open scoped BigOperators Matrix ComplexOrder

namespace TNLean.PEPS

variable {width height : ℕ} [NeZero width] [NeZero height]
variable [Fact (2 < width)] [Fact (2 < height)]
local instance fluxDensityWidthOne : Fact (1 < width) :=
  ⟨by have := Fact.out (p := 2 < width); omega⟩
local instance fluxDensityHeightOne : Fact (1 < height) :=
  ⟨by have := Fact.out (p := 2 < height); omega⟩
local notation "X" => TorusVertex width height
local notation "Γₜ" => torusGraph width height
local instance fluxDensityQuiver : Quiver X := torusDualQuiver width height

/-- The actual inserted group labels of a constructed dual detour are identity
on every physical bond incident to the observation region. The group need not
be abelian. Source: SCP10, Definition 6.13 and Lemma 6.14. -/
theorem exists_torusDualPath_trivial_on_incident {G : Type*} [Group G]
    (R : Finset X)
    (hSC : IsSimplyConnected (torusRegionRealization (torusIncidentDualPlaquettes R)))
    {a b : X} (p : TorusDualPath a b)
    (ha : a ∉ torusIncidentDualPlaquettes R) (hb : b ∉ torusIncidentDualPlaquettes R)
    (g : G) :
    ∃ q : TorusDualPath a b,
      torusDualPathDisplacement q = torusDualPathDisplacement p ∧
        ∀ v : X,
          ((v ∈ R ∨ (v.1 + 1, v.2) ∈ R) → (torusDualFluxLabels g q).1 v = 1) ∧
            ((v ∈ R ∨ (v.1, v.2 + 1) ∈ R) → (torusDualFluxLabels g q).2 v = 1) := by
  obtain ⟨q, hd, hq⟩ := exists_torusDualPath_zero_crossings_on_incident R hSC p ha hb
  refine ⟨q, hd, fun v ↦ ⟨?_, ?_⟩⟩
  · intro hv
    simp only [torusDualFluxLabels, torusFluxPowerLabels, (hq v).1 hv, zpow_zero]
  · intro hv
    simp only [torusDualFluxLabels, torusFluxPowerLabels, (hq v).2 hv, zpow_zero]

private theorem graph_labels_one {G : Type*} [Group G] :
    torusGraphRegularLabels (width := width) (height := height) (1 : X → G) 1 = fun _ ↦ 1 := by
  funext f
  unfold torusGraphRegularLabels
  cases he : torusEdgeEquiv.symm f <;> simp

private theorem incident_ofAdj_iff (R : Finset X) {a b : X} (h : (Γₜ).Adj a b) :
    IsRegionIncidentEdge R (ManyBody.Edge.ofAdj h) ↔ a ∈ R ∨ b ∈ R := by
  rcases ManyBody.Edge.ofAdj_endpoints h with h | h
  · simp only [IsRegionIncidentEdge, h.1, h.2]
  · simp only [IsRegionIncidentEdge, h.1, h.2, or_comm]

section ClosedFluxDensity

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {d : ℕ}

omit [NeZero width] [NeZero height] [Fact (2 < width)] [Fact (2 < height)]
  [Fintype G] [DecidableEq G] in
private theorem loop_labels_flat (g : G) {a : X} (p : TorusDualPath a a) :
    IsTorusFlat (torusDualFluxLabels g p).1 (fun v ↦ ((torusDualFluxLabels g p).2 v)⁻¹) := by
  rw [isTorusFlat_iff_bond]
  intro v
  have h := torusBondPlaquetteHolonomy_torusDualFluxLabels_loop g p v
  unfold torusBondPlaquetteHolonomy at h
  have he := congrArg (fun z ↦ (torusDualFluxLabels g p).1 v * z *
    (torusDualFluxLabels g p).2 v) h
  simpa only [mul_assoc, mul_inv_cancel_left, inv_mul_cancel, mul_one, one_mul] using he

omit [Fact (2 < width)] [Fact (2 < height)] in
private theorem flat_cut_eq_closure
    (A : G → G → G → G → Fin d → ℂ)
    (hA : ∀ g, siteMap A ∘ₗ torusLegRep (leftRegularMatrix G) g = siteMap A)
    (t : TorusBondLabels width height G)
    (ht : IsTorusFlat t.1 (fun v ↦ (t.2 v)⁻¹)) (R : Finset X) :
    ∃ u v : G, Commute u v ∧ torusBondRegularPhysicalCutMatrix A t R =
      fun σ τ ↦ torusGClosure (leftRegularMatrix G) A u v (assembleRegionσ R σ τ) := by
  obtain ⟨k, u, v, huv, hk⟩ := exists_torusBondGauge_eq_closure t ht
  refine ⟨u, v, huv, ?_⟩
  ext σ τ
  have h := torusBondNetwork_torusBondGauge (leftRegularMatrix G) (fun _ ↦ A)
    (fun _ ↦ hA) (assembleRegionσ R σ τ) k t
  rw [hk] at h
  have hh : (fun w : X ↦ leftRegularMatrix G ((torusBondClosureLabels u v).1 w)) =
      torusHorizontalClosure (leftRegularMatrix G) v := by
    funext w
    simp only [torusBondClosureLabels, torusHorizontalClosure]
    split_ifs <;> simp
  have hv : (fun w : X ↦ leftRegularMatrix G ((torusBondClosureLabels u v).2 w)) =
      torusVerticalClosure (leftRegularMatrix G) u := by
    funext w
    simp only [torusBondClosureLabels, torusVerticalClosure]
    split_ifs <;> simp
  rw [hh, hv] at h
  exact h.symm

/-- Every closed flux string has the vacuum normalized reduced density on a
connected, simply connected physical region. This includes winding loops;
nonzero normalization is derived from regular G-isometry. The two global
states are not asserted equal. Source: SCP10, Lemma 6.14 and Theorem 6.9. -/
theorem IsGIsometric.torusClosedFlux_normalized_density_eq_vacuum
    {A : G → G → G → G → Fin d → ℂ}
    (hA : IsGIsometric (torusLegRep (leftRegularMatrix G)) (siteMap A))
    (R : Finset X) (hR : ((Γₜ).induce (R : Set X)).Connected)
    (hSC : IsSimplyConnected (torusRegionRealization R))
    (g : G) {a : X} (p : TorusDualPath a a) :
    let M := torusBondRegularPhysicalCutMatrix A (torusDualFluxLabels g p) R
    let M₀ := torusBondRegularPhysicalCutMatrix A 1 R
    (M * M.conjTranspose).trace⁻¹ • (M * M.conjTranspose) =
      (M₀ * M₀.conjTranspose).trace⁻¹ • (M₀ * M₀.conjTranspose) := by
  classical
  obtain ⟨ρ, hρ⟩ := hA.exists_torusPhysicalCut_common_density_of_isSimplyConnected R hR hSC
  have hloop (s : G) {b : X} (q : TorusDualPath b b) :
      let M := torusBondRegularPhysicalCutMatrix A (torusDualFluxLabels s q) R
      (M * M.conjTranspose).trace⁻¹ • (M * M.conjTranspose) = ρ := by
    obtain ⟨u, v, huv, hcut⟩ := flat_cut_eq_closure A hA.invariant
      (torusDualFluxLabels s q) (loop_labels_flat s q) R
    let pairs : Unit → G × G := fun _ ↦ (u, v)
    let μ : Unit → ℂ := fun _ ↦ 1
    have hM : (fun σ τ ↦ torusClosureSuperpositionCut A pairs μ R (σ, τ)) =
        torusBondRegularPhysicalCutMatrix A (torusDualFluxLabels s q) R := by
      rw [hcut]
      ext σ τ
      simp [torusClosureSuperpositionCut, pairs, μ]
    have hne : torusClosureSuperpositionCut A pairs μ R ≠ 0 := by
      intro hz
      have hEq : torusBondRegularPhysicalCutMatrix A (torusDualFluxLabels s q) R =
          torusLabelledRegularPhysicalCutMatrix A (torusDualFluxLabels s q) R := by
        ext σ τ
        exact (torusLabelledNetworkState_eq_torusBondNetwork A
          (torusLabelledBondMatrix (leftRegularMatrix G) (torusDualFluxLabels s q))
          (assembleRegionσ R σ τ)).symm
      apply hA.toIsGInjective.torusLabelledRegular_cutMatrix_ne_zero (torusDualFluxLabels s q) R
      rw [← hEq, ← hM, hz]
      rfl
    have hd := hρ pairs (fun _ ↦ huv) μ hne
    simpa only [hM] using hd.2.1
  have hvac := hloop 1 (.nil : TorusDualPath a a)
  have hnil : torusDualFluxLabels (1 : G) (.nil : TorusDualPath a a) = 1 := by
    ext v <;> simp [torusDualFluxLabels, torusFluxPowerLabels]
  rw [hnil] at hvac
  exact (hloop g p).trans hvac.symm

end ClosedFluxDensity

section CentralFluxDensity

variable {G : Type*} [Group G]

private theorem graph_labels_central (t : TorusBondLabels width height G)
    (hh : ∀ v x, Commute (t.1 v) x) (hv : ∀ v x, Commute (t.2 v) x) :
    ∀ f x, Commute (torusGraphRegularLabels t.1 t.2 f) x := by
  intro f x
  unfold torusGraphRegularLabels
  cases he : torusEdgeEquiv.symm f with
  | inl v =>
    change Commute (if f.val.1 = v then t.1 v else (t.1 v)⁻¹) x
    split_ifs <;> first | exact hh v x | exact (hh v x).inv_left
  | inr v =>
    change Commute (if f.val.1 = v then (t.2 v)⁻¹ else t.2 v) x
    split_ifs <;> first | exact hv v x | exact (hv v x).inv_left

private theorem graph_labels_incident (R : Finset X) (t : TorusBondLabels width height G)
    (ht : ∀ v : X,
      ((v ∈ R ∨ (v.1 + 1, v.2) ∈ R) → t.1 v = 1) ∧
        ((v ∈ R ∨ (v.1, v.2 + 1) ∈ R) → t.2 v = 1)) :
    ∀ f : Edge (Γₜ), IsRegionIncidentEdge R f → torusGraphRegularLabels t.1 t.2 f = 1 := by
  intro f hf
  obtain ⟨z, rfl⟩ := torusEdgeEquiv.surjective f
  rcases z with v | v
  · change torusGraphRegularLabels t.1 t.2 (torusRightEdge v) = 1
    have hi : v ∈ R ∨ (v.1 + 1, v.2) ∈ R :=
      (incident_ofAdj_iff R (torusGraph_adj_right v.1 v.2)).mp hf
    unfold torusGraphRegularLabels
    rw [show torusEdgeEquiv.symm (torusRightEdge v) = Sum.inl v from
      torusEdgeEquiv.symm_apply_apply (Sum.inl v)]
    simp only [(ht v).1 hi, inv_one, ite_self]
  · change torusGraphRegularLabels t.1 t.2 (torusUpEdge v) = 1
    have hi : v ∈ R ∨ (v.1, v.2 + 1) ∈ R :=
      (incident_ofAdj_iff R (torusGraph_adj_up v.1 v.2)).mp hf
    unfold torusGraphRegularLabels
    rw [show torusEdgeEquiv.symm (torusUpEdge v) = Sum.inr v from
      torusEdgeEquiv.symm_apply_apply (Sum.inr v)]
    simp only [(ht v).2 hi, inv_one, ite_self]

variable [Fintype G] [DecidableEq G] {d : ℕ}

/-- An actual finite open or closed central flux string has the vacuum reduced
matrix on a physical region whose computed dual corner collar is simply
connected and excludes both endpoints. Both physical cuts are derived nonzero,
and their normalized densities agree. No avoiding path or density premise is
supplied. Source: SCP10, Definition 6.13 and Lemma 6.14. -/
theorem IsGIsometric.torusCentralFlux_normalized_density_eq_vacuum
    {A : G → G → G → G → Fin d → ℂ}
    (hA : IsGIsometric (torusLegRep (leftRegularMatrix G)) (siteMap A))
    (R : Finset X)
    (hSC : IsSimplyConnected (torusRegionRealization (torusIncidentDualPlaquettes R)))
    (g : G) (hg : ∀ x, Commute g x) {a b : X} (p : TorusDualPath a b)
    (ha : a ∉ torusIncidentDualPlaquettes R) (hb : b ∉ torusIncidentDualPlaquettes R) :
    let M := torusBondRegularPhysicalCutMatrix A (torusDualFluxLabels g p) R
    let M₀ := torusBondRegularPhysicalCutMatrix A 1 R
    M ≠ 0 ∧ M₀ ≠ 0 ∧ M * M.conjTranspose = M₀ * M₀.conjTranspose ∧
      (M * M.conjTranspose).trace⁻¹ • (M * M.conjTranspose) =
        (M₀ * M₀.conjTranspose).trace⁻¹ • (M₀ * M₀.conjTranspose) := by
  obtain ⟨q, hd, hq⟩ := exists_torusDualPath_trivial_on_incident R hSC p ha hb g
  have hhom : TorusDualHomotopy Set.univ p q :=
    (torusDualHomotopy_univ_iff_displacement_eq p q).mpr hd.symm
  have hcut : torusBondRegularPhysicalCutMatrix A (torusDualFluxLabels g q) R =
      torusBondRegularPhysicalCutMatrix A (torusDualFluxLabels g p) R := by
    ext σ τ
    exact hhom.torusBondNetwork_eq (leftRegularMatrix G) (fun _ ↦ A)
      (fun _ _ ↦ hA.invariant) (assembleRegionσ R σ τ) g
  have hc := graph_labels_central (torusDualFluxLabels g q)
    (fun _ x ↦ (hg x).zpow_left _) (fun _ x ↦ (hg x).zpow_left _)
  have hi := graph_labels_incident R (torusDualFluxLabels g q) hq
  have hred := regularPhysicalCutMatrix_reduced_eq_of_central (torusIncidentSite A)
    (fun v ↦ hA.isGIsometric_torusIncidentSite v)
    (torusGraphRegularLabels (torusDualFluxLabels g q).1 (torusDualFluxLabels g q).2) hc R hi
  have hvac : torusBondRegularPhysicalCutMatrix A 1 R =
      regularPhysicalCutMatrix (torusIncidentSite A) R := by
    rw [torusBondRegularPhysicalCutMatrix_eq_regularPhysicalCutMatrix]
    change regularPhysicalCutMatrix (regularTwistedSite (torusIncidentSite A)
      (torusGraphRegularLabels (1 : X → G) 1)) R = _
    rw [graph_labels_one, regularTwistedSite_one]
  have hn : torusBondRegularPhysicalCutMatrix A (torusDualFluxLabels g q) R *
        (torusBondRegularPhysicalCutMatrix A (torusDualFluxLabels g q) R).conjTranspose =
      torusBondRegularPhysicalCutMatrix A 1 R *
        (torusBondRegularPhysicalCutMatrix A 1 R).conjTranspose := by
    rw [torusBondRegularPhysicalCutMatrix_eq_regularPhysicalCutMatrix A
      (torusDualFluxLabels g q) R, hvac]
    exact hred
  rw [hcut] at hn
  have hnil : torusDualFluxLabels (1 : G) (.nil : TorusDualPath a a) = 1 := by
    ext v <;> simp [torusDualFluxLabels, torusFluxPowerLabels]
  have hnz : ∀ (s : G) {c e : X} (r : TorusDualPath c e),
      torusBondRegularPhysicalCutMatrix A (torusDualFluxLabels s r) R ≠ 0 := by
    intro s c e r
    have hEq : torusBondRegularPhysicalCutMatrix A (torusDualFluxLabels s r) R =
        torusLabelledRegularPhysicalCutMatrix A (torusDualFluxLabels s r) R := by
      ext σ τ
      exact (torusLabelledNetworkState_eq_torusBondNetwork A
        (torusLabelledBondMatrix (leftRegularMatrix G) (torusDualFluxLabels s r))
        (assembleRegionσ R σ τ)).symm
    rw [hEq]
    exact hA.toIsGInjective.torusLabelledRegular_cutMatrix_ne_zero (torusDualFluxLabels s r) R
  have hzero := hnz 1 (.nil : TorusDualPath a a)
  rw [hnil] at hzero
  refine ⟨hnz g p, hzero, hn, ?_⟩
  rw [hn]

end CentralFluxDensity

section NoncentralAndEnvelopeDensity

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {d : ℕ}

/-- An actual avoiding flux string with arbitrary insertion element has the
vacuum normalized reduced density on a connected, simply connected physical
region. The exterior collar supplies the untwisted component and all actual
cuts are derived nonzero. Conditional avoiding-path form of SCP10, Lemma 6.14. -/
theorem IsGIsometric.torusAvoidingFlux_normalized_density_eq_vacuum
    {A : G → G → G → G → Fin d → ℂ}
    (hA : IsGIsometric (torusLegRep (leftRegularMatrix G)) (siteMap A))
    (R : Finset X) (hR : ((Γₜ).induce (R : Set X)).Connected)
    (hSC : IsSimplyConnected (torusRegionRealization R))
    (g : G) {a b : X} (p : TorusDualPath a b)
    (hp : ∀ v ∈ (torusDualPathGraphWalk p).support, v ∉ torusIncidentDualPlaquettes R) :
    let M := torusBondRegularPhysicalCutMatrix A (torusDualFluxLabels g p) R
    let M₀ := torusBondRegularPhysicalCutMatrix A 1 R
    M ≠ 0 ∧ M₀ ≠ 0 ∧
      (M * M.conjTranspose).trace⁻¹ • (M * M.conjTranspose) =
        (M₀ * M₀.conjTranspose).trace⁻¹ • (M₀ * M₀.conjTranspose) := by
  obtain ⟨U, hU, o, hu, hboundary⟩ :=
    exists_torusFlux_untwisted_boundary_component R hSC p hp g
  have hi := torusDualFlux_graphLabels_eq_one_on_incident_of_avoids R p hp g
  have hd := regularPhysicalCutMatrix_normalized_reduced_eq_of_untwisted_boundary_component
    (torusIncidentSite A) (fun v => hA.isGIsometric_torusIncidentSite v)
    R hR (torusGraph_compl_connected_of_isSimplyConnected R hSC hR)
    (nonempty_torusRegionBoundaryEdge_of_isSimplyConnected R hSC hR)
    U hU o (torusGraphRegularLabels (torusDualFluxLabels g p).1
      (torusDualFluxLabels g p).2) hu hboundary hi
  have hvac : torusBondRegularPhysicalCutMatrix A 1 R =
      regularPhysicalCutMatrix (torusIncidentSite A) R := by
    rw [torusBondRegularPhysicalCutMatrix_eq_regularPhysicalCutMatrix]
    change regularPhysicalCutMatrix (regularTwistedSite (torusIncidentSite A)
      (torusGraphRegularLabels (1 : X → G) 1)) R = _
    rw [graph_labels_one, regularTwistedSite_one]
  rw [torusBondRegularPhysicalCutMatrix_eq_regularPhysicalCutMatrix A
    (torusDualFluxLabels g p) R, hvac]
  exact hd

/-- Construct a same-displacement avoiding detour and derive the vacuum
normalized density of the actual original native open or closed flux string.
The insertion is arbitrary, including noncentral elements of nonabelian finite
groups. Physical simple connectedness and simple connectedness of the computed
forbidden dual cells are separate explicit hypotheses. No detour, homotopy,
component, gauge, density or nonzero-cut premise is supplied. Source: SCP10,
Theorem 6.9 and Lemma 6.14 under the stated geometric conditions. -/
theorem IsGIsometric.torusFlux_normalized_density_eq_vacuum_of_isSimplyConnected
    {A : G → G → G → G → Fin d → ℂ}
    (hA : IsGIsometric (torusLegRep (leftRegularMatrix G)) (siteMap A))
    (R : Finset X) (hR : ((Γₜ).induce (R : Set X)).Connected)
    (hSC : IsSimplyConnected (torusRegionRealization R))
    (hBSC : IsSimplyConnected (torusRegionRealization (torusIncidentDualPlaquettes R)))
    (g : G) {a b : X} (p : TorusDualPath a b)
    (ha : a ∉ torusIncidentDualPlaquettes R) (hb : b ∉ torusIncidentDualPlaquettes R) :
    let M := torusBondRegularPhysicalCutMatrix A (torusDualFluxLabels g p) R
    let M₀ := torusBondRegularPhysicalCutMatrix A 1 R
    M ≠ 0 ∧ M₀ ≠ 0 ∧
      (M * M.conjTranspose).trace⁻¹ • (M * M.conjTranspose) =
        (M₀ * M₀.conjTranspose).trace⁻¹ • (M₀ * M₀.conjTranspose) := by
  obtain ⟨q, hd, hq⟩ := exists_torusDualPath_avoiding_of_isSimplyConnected
    (torusIncidentDualPlaquettes R) hBSC p ha hb
  have hhom : TorusDualHomotopy Set.univ p q :=
    (torusDualHomotopy_univ_iff_displacement_eq p q).mpr hd.symm
  have hcut : torusBondRegularPhysicalCutMatrix A (torusDualFluxLabels g q) R =
      torusBondRegularPhysicalCutMatrix A (torusDualFluxLabels g p) R := by
    ext σ τ
    exact hhom.torusBondNetwork_eq (leftRegularMatrix G) (fun _ => A)
      (fun _ _ => hA.invariant) (assembleRegionσ R σ τ) g
  have hresult := hA.torusAvoidingFlux_normalized_density_eq_vacuum R hR hSC g q hq
  simpa only [hcut] using hresult

/-- Every subregion of an admissible simply connected envelope has the actual
native vacuum normalized flux density. The subregion has no connectedness or
topology hypothesis; the envelope retains both explicit simple connectedness
conditions and endpoint exclusions. Both cuts are derived nonzero.
Source: SCP10, Lemma 6.14, under these envelope conditions. -/
theorem IsGIsometric.torusFlux_normalized_density_eq_vacuum_of_subset_isSimplyConnected
    {A : G → G → G → G → Fin d → ℂ}
    (hA : IsGIsometric (torusLegRep (leftRegularMatrix G)) (siteMap A))
    (R S : Finset X) (hRS : R ⊆ S)
    (hS : ((Γₜ).induce (S : Set X)).Connected)
    (hSC : IsSimplyConnected (torusRegionRealization S))
    (hBSC : IsSimplyConnected (torusRegionRealization (torusIncidentDualPlaquettes S)))
    (g : G) {a b : X} (p : TorusDualPath a b)
    (ha : a ∉ torusIncidentDualPlaquettes S) (hb : b ∉ torusIncidentDualPlaquettes S) :
    let M := torusBondRegularPhysicalCutMatrix A (torusDualFluxLabels g p) R
    let M₀ := torusBondRegularPhysicalCutMatrix A 1 R
    M ≠ 0 ∧ M₀ ≠ 0 ∧
      (M * M.conjTranspose).trace⁻¹ • (M * M.conjTranspose) =
        (M₀ * M₀.conjTranspose).trace⁻¹ • (M₀ * M₀.conjTranspose) := by
  let ψ : (X → Fin d) → ℂ := fun σ => torusBondNetwork
    (fun x c => A c.1 c.2.1 c.2.2.1 c.2.2.2 (σ x))
    (fun x => leftRegularMatrix G ((torusDualFluxLabels g p).1 x))
    (fun x => leftRegularMatrix G ((torusDualFluxLabels g p).2 x))
  let φ : (X → Fin d) → ℂ := fun σ => torusBondNetwork
    (fun x c => A c.1 c.2.1 c.2.2.1 c.2.2.2 (σ x))
    (fun _ => leftRegularMatrix G 1) (fun _ => leftRegularMatrix G 1)
  obtain ⟨hψ, hφ, hd⟩ :=
    hA.torusFlux_normalized_density_eq_vacuum_of_isSimplyConnected S hS hSC hBSC g p ha hb
  have hnψ : regionPhysicalCutMatrix ψ R ≠ 0 :=
    (regionPhysicalCutMatrix_ne_zero_iff ψ R).mpr
      ((regionPhysicalCutMatrix_ne_zero_iff ψ S).mp hψ)
  have hnφ : regionPhysicalCutMatrix φ R ≠ 0 :=
    (regionPhysicalCutMatrix_ne_zero_iff φ R).mpr
      ((regionPhysicalCutMatrix_ne_zero_iff φ S).mp hφ)
  exact ⟨hnψ, hnφ, regionPhysicalCutMatrix_normalized_reduced_eq_of_subset ψ φ hRS hd⟩

end NoncentralAndEnvelopeDensity

section ZeroCrossingDensity

/-- The finite physical graph retaining precisely native bonds with zero
signed crossing count. Periodic seams use the same native base coordinates;
the definition is independent of any flux group or insertion element. -/
def torusDualZeroCrossingGraph {a b : X} (p : TorusDualPath a b) : SimpleGraph X where
  Adj v w := (Γₜ).Adj v w ∧
    ((w = (v.1 + 1, v.2) ∧ (torusDualPathCrossings p).1 v = 0) ∨
      (v = (w.1 + 1, w.2) ∧ (torusDualPathCrossings p).1 w = 0) ∨
      (w = (v.1, v.2 + 1) ∧ (torusDualPathCrossings p).2 v = 0) ∨
      (v = (w.1, w.2 + 1) ∧ (torusDualPathCrossings p).2 w = 0))
  symm := ⟨by
    intro v w h
    refine ⟨h.1.symm, ?_⟩
    rcases h.2 with h | h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inr (Or.inr (Or.inl h))⟩
  loopless := ⟨fun _ h => (SimpleGraph.ne_of_adj _ h.1) rfl⟩

variable {G : Type*} [Group G]

private theorem positive_transport {a b : X} (p : TorusDualPath a b) (g : G)
    (v : X) :
    ((torusDualPathCrossings p).1 v = 0 →
      ∀ h : (Γₜ).Adj v (v.1 + 1, v.2),
        regularDirectedTransport (v := v) (w := (v.1 + 1, v.2))
          (torusGraphRegularLabels (torusDualFluxLabels g p).1
            (torusDualFluxLabels g p).2) h = 1) ∧
    ((torusDualPathCrossings p).2 v = 0 →
      ∀ h : (Γₜ).Adj v (v.1, v.2 + 1),
        regularDirectedTransport (v := v) (w := (v.1, v.2 + 1))
          (torusGraphRegularLabels (torusDualFluxLabels g p).1
            (torusDualFluxLabels g p).2) h = 1) := by
  constructor
  · intro hz h
    change torusNativeRightTransport
      (torusGraphRegularLabels (torusDualFluxLabels g p).1 (torusDualFluxLabels g p).2) v = 1
    rw [torusNativeRightTransport_torusGraphRegularLabels]
    simp only [torusDualFluxLabels, torusFluxPowerLabels, hz, zpow_zero]
  · intro hz h
    change torusNativeUpTransport
      (torusGraphRegularLabels (torusDualFluxLabels g p).1 (torusDualFluxLabels g p).2) v = 1
    rw [torusNativeUpTransport_torusGraphRegularLabels]
    simp only [torusDualFluxLabels, torusFluxPowerLabels, hz, zpow_zero, inv_one]

/-- Every edge of the computed zero-crossing graph has identity actual
directed flux transport, for arbitrary groups and insertion elements. -/
theorem torusDualFlux_transport_eq_one_of_zero_crossing_edge
    {a b : X} (p : TorusDualPath a b) (g : G) {v w : X}
    (h : (torusDualZeroCrossingGraph p).Adj v w) :
    regularDirectedTransport (v := v) (w := w)
      (torusGraphRegularLabels (torusDualFluxLabels g p).1
        (torusDualFluxLabels g p).2) h.1 = 1 := by
  rcases h with ⟨hΓ, h⟩
  rcases h with ⟨rfl, hz⟩ | ⟨rfl, hz⟩ | ⟨rfl, hz⟩ | ⟨rfl, hz⟩
  · exact (positive_transport p g v).1 hz hΓ
  · apply (regularDirectedTransport_symm (v := w) (w := (w.1 + 1, w.2))
      (torusGraphRegularLabels (torusDualFluxLabels g p).1
        (torusDualFluxLabels g p).2) hΓ.symm).trans
    simp only [(positive_transport p g w).1 hz hΓ.symm, inv_one]
  · exact (positive_transport p g v).2 hz hΓ
  · apply (regularDirectedTransport_symm (v := w) (w := (w.1, w.2 + 1))
      (torusGraphRegularLabels (torusDualFluxLabels g p).1
        (torusDualFluxLabels g p).2) hΓ.symm).trans
    simp only [(positive_transport p g w).2 hz hΓ.symm, inv_one]

private theorem incident_labels_one (R : Finset X) {a b : X} (p : TorusDualPath a b)
    (hz : ∀ v : X,
      ((v ∈ R ∨ (v.1 + 1, v.2) ∈ R) → (torusDualPathCrossings p).1 v = 0) ∧
      ((v ∈ R ∨ (v.1, v.2 + 1) ∈ R) → (torusDualPathCrossings p).2 v = 0))
    (g : G) (f : Edge (Γₜ)) (hf : IsRegionIncidentEdge R f) :
    torusGraphRegularLabels (torusDualFluxLabels g p).1 (torusDualFluxLabels g p).2 f = 1 := by
  obtain ⟨z, rfl⟩ := torusEdgeEquiv.surjective f
  rcases z with v | v
  · change torusGraphRegularLabels (torusDualFluxLabels g p).1
      (torusDualFluxLabels g p).2 (torusRightEdge v) = 1
    have hi := (incident_ofAdj_iff R (torusGraph_adj_right v.1 v.2)).mp hf
    have he := (hz v).1 hi
    unfold torusGraphRegularLabels
    rw [show torusEdgeEquiv.symm (torusRightEdge v) = Sum.inl v from
      torusEdgeEquiv.symm_apply_apply (Sum.inl v)]
    simp only [torusDualFluxLabels, torusFluxPowerLabels, he, zpow_zero, inv_one, ite_self]
  · change torusGraphRegularLabels (torusDualFluxLabels g p).1
      (torusDualFluxLabels g p).2 (torusUpEdge v) = 1
    have hi := (incident_ofAdj_iff R (torusGraph_adj_up v.1 v.2)).mp hf
    have he := (hz v).2 hi
    unfold torusGraphRegularLabels
    rw [show torusEdgeEquiv.symm (torusUpEdge v) = Sum.inr v from
      torusEdgeEquiv.symm_apply_apply (Sum.inr v)]
    simp only [torusDualFluxLabels, torusFluxPowerLabels, he, zpow_zero, inv_one, ite_self]

variable [Fintype G] [DecidableEq G] {d : ℕ}

/-- A finite, group-independent graph criterion for actual native vacuum
normalized density. The observed graph and complement are connected, the
boundary is nonempty, incident signed counts vanish, and one component of
the computed complementary zero-crossing graph contains all boundary ends.
No topology, supplied gauge, Gram identity or nonzero cut is assumed.
Source: SCP10, Theorem 6.9 and Lemma 6.14 under these graph conditions. -/
theorem IsGIsometric.torusFlux_normalized_density_eq_vacuum_of_zero_crossing_connectivity
    {A : G → G → G → G → Fin d → ℂ}
    (hA : IsGIsometric (torusLegRep (leftRegularMatrix G)) (siteMap A))
    (R : Finset X) (hR : ((Γₜ).induce (R : Set X)).Connected)
    (hS : ((Γₜ).induce ((Finset.univ \ R : Finset X) : Set X)).Connected)
    (hB : Nonempty {e : Edge (Γₜ) // IsRegionBoundaryEdge R e})
    (g : G) {a b : X} (p : TorusDualPath a b)
    (hz : ∀ v : X,
      ((v ∈ R ∨ (v.1 + 1, v.2) ∈ R) → (torusDualPathCrossings p).1 v = 0) ∧
      ((v ∈ R ∨ (v.1, v.2 + 1) ∈ R) → (torusDualPathCrossings p).2 v = 0))
    (hc : ∃ o : {v : X // v ∈ Finset.univ \ R},
      ∀ v : {v : X // v ∈ Finset.univ \ R}, (∃ w ∈ R, (Γₜ).Adj v.val w) →
        ((torusDualZeroCrossingGraph p).induce
          ((Finset.univ \ R : Finset X) : Set X)).Reachable o v) :
    let M := torusBondRegularPhysicalCutMatrix A (torusDualFluxLabels g p) R
    let M₀ := torusBondRegularPhysicalCutMatrix A 1 R
    M ≠ 0 ∧ M₀ ≠ 0 ∧
      (M * M.conjTranspose).trace⁻¹ • (M * M.conjTranspose) =
        (M₀ * M₀.conjTranspose).trace⁻¹ • (M₀ * M₀.conjTranspose) := by
  obtain ⟨o, ho⟩ := hc
  let U := (torusDualZeroCrossingGraph p).induce
    ((Finset.univ \ R : Finset X) : Set X)
  have hU : U ≤ (Γₜ).induce ((Finset.univ \ R : Finset X) : Set X) :=
    fun _ _ h => h.1
  have hd := regularPhysicalCutMatrix_normalized_reduced_eq_of_untwisted_boundary_component
    (torusIncidentSite A) (fun v => hA.isGIsometric_torusIncidentSite v) R hR hS hB U hU o
    (torusGraphRegularLabels (torusDualFluxLabels g p).1 (torusDualFluxLabels g p).2)
    (fun {_ _} h => torusDualFlux_transport_eq_one_of_zero_crossing_edge p g h)
    ho (incident_labels_one R p hz g)
  have hvac : torusBondRegularPhysicalCutMatrix A 1 R =
      regularPhysicalCutMatrix (torusIncidentSite A) R := by
    rw [torusBondRegularPhysicalCutMatrix_eq_regularPhysicalCutMatrix]
    change regularPhysicalCutMatrix (regularTwistedSite (torusIncidentSite A)
      (torusGraphRegularLabels (1 : X → G) 1)) R = _
    rw [graph_labels_one, regularTwistedSite_one]
  rw [torusBondRegularPhysicalCutMatrix_eq_regularPhysicalCutMatrix A
    (torusDualFluxLabels g p) R, hvac]
  exact hd

end ZeroCrossingDensity

end TNLean.PEPS
