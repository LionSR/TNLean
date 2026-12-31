/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Graph.Cell.IntegerCellExteriorCollar
public import TNLean.PEPS.Graph.DualHomotopy.TorusDualHomotopyAvoidance
public import TNLean.PEPS.Injectivity.TorusSector.TorusDualFluxString
public import TNLean.PEPS.ParentHamiltonian.Torus.TorusInsertedGraphNetwork
public import TNLean.PEPS.Graph.Cell.TorusExteriorPathApproximation
import TNLean.PEPS.ParentHamiltonian.Torus.TorusNativeFluxHolonomy
import TNLean.PEPS.Graph.Cell.IntegerCellBoundaryContour
import TNLean.PEPS.Graph.Cell.TorusRegionBoundaryLift
import TNLean.PEPS.Graph.Cell.TorusRegionExteriorCollar

/-!
# Untwisted exterior collar and boundary component for avoiding flux paths

Every safe exterior collar edge of a lifted planar region has an adjacent dual
plaquette with an observed corner. A native dual path avoiding all forbidden
plaquettes with observed corners therefore crosses no bond incident to the
region and no safe exterior collar edge, giving identity ordered-edge insertions
and identity directed group transport without centrality.

For a physical observation region whose closed-cell realization is simply
connected, projecting the connected safe exterior collar of its planar integer
lift into the physical complement supplies an untwisted subgraph and root
reaching every complementary boundary endpoint.

Source: SCP10, arXiv:1001.3807v3, Definition 6.13, Theorem 6.9, and Lemma 6.14,
local source lines 1935–1990 and 2174–2214.

**Scope restriction (simply connected physical realization and avoiding path):**
Both torus periods are at least three. The boundary-component construction
takes an avoiding dual path and simple connectedness of the observation
region's closed-cell realization; constructing the avoiding detour and deducing
vacuum reduced density are proved in `TorusFluxVacuumDensity`. See
`docs/paper-gaps/scp10_dual_flux_string_deformation.tex`.
-/

@[expose] public section

open ManyBody (Edge IsRegionIncidentEdge)

noncomputable section
namespace TNLean.PEPS

variable {width height : ℕ} [NeZero width] [NeZero height]
variable [Fact (2 < width)] [Fact (2 < height)]
local notation "X" => TorusVertex width height
local notation "Γₜ" => torusGraph width height
attribute [local instance] torusDualQuiver

omit [Fact (2 < width)] [Fact (2 < height)] in
private theorem step_zero (R : Finset X) {a b : X} (e : TorusDualStep a b)
    (ha : a ∉ torusIncidentDualPlaquettes R) (hb : b ∉ torusIncidentDualPlaquettes R)
    (v : X) :
    ((v ∈ torusIncidentDualPlaquettes R ∨ (v.1, v.2 - 1) ∈ torusIncidentDualPlaquettes R) →
      e.crossings.1 v = 0) ∧
    ((v ∈ torusIncidentDualPlaquettes R ∨ (v.1 - 1, v.2) ∈ torusIncidentDualPlaquettes R) →
      e.crossings.2 v = 0) := by
  cases e with
  | east x y =>
    refine ⟨fun _ => rfl, ?_⟩
    intro hv
    have hne : v ≠ (x + 1, y) := by
      rintro rfl
      rcases hv with hv | hv
      · exact hb hv
      · exact ha (by simpa only [add_sub_cancel_right] using hv)
    simp [TorusDualStep.crossings, torusPointMass, hne]
  | west x y =>
    refine ⟨fun _ => rfl, ?_⟩
    intro hv
    have hne : v ≠ (x + 1, y) := by
      rintro rfl
      rcases hv with hv | hv
      · exact ha hv
      · exact hb (by simpa only [add_sub_cancel_right] using hv)
    simp [TorusDualStep.crossings, torusPointMass, hne]
  | north x y =>
    refine ⟨?_, fun _ => rfl⟩
    intro hv
    have hne : v ≠ (x, y + 1) := by
      rintro rfl
      rcases hv with hv | hv
      · exact hb hv
      · exact ha (by simpa only [add_sub_cancel_right] using hv)
    simp [TorusDualStep.crossings, torusPointMass, hne]
  | south x y =>
    refine ⟨?_, fun _ => rfl⟩
    intro hv
    have hne : v ≠ (x, y + 1) := by
      rintro rfl
      rcases hv with hv | hv
      · exact ha hv
      · exact hb (by simpa only [add_sub_cancel_right] using hv)
    simp [TorusDualStep.crossings, torusPointMass, hne]

private theorem path_zero (R : Finset X) {a b : X} (p : TorusDualPath a b)
    (h : ∀ v ∈ (torusDualPathGraphWalk p).support, v ∉ torusIncidentDualPlaquettes R) :
    ∀ v : X,
      ((v ∈ torusIncidentDualPlaquettes R ∨
        (v.1, v.2 - 1) ∈ torusIncidentDualPlaquettes R) →
        (torusDualPathCrossings p).1 v = 0) ∧
      ((v ∈ torusIncidentDualPlaquettes R ∨
        (v.1 - 1, v.2) ∈ torusIncidentDualPlaquettes R) →
        (torusDualPathCrossings p).2 v = 0) := by
  revert h
  induction p with
  | nil => intro _ v; exact ⟨fun _ => rfl, fun _ => rfl⟩
  | @cons b c p e ih =>
    intro h v
    have hp : ∀ w ∈ (torusDualPathGraphWalk p).support,
        w ∉ torusIncidentDualPlaquettes R := by
      intro w hw
      apply h w
      simp only [torusDualPathGraphWalk, SimpleGraph.Walk.mem_support_append_iff]
      exact Or.inl hw
    have hb := hp b (torusDualPathGraphWalk p).end_mem_support
    have hc := h c (torusDualPathGraphWalk (p.cons e)).end_mem_support
    obtain ⟨hph, hpv⟩ := ih hp v
    obtain ⟨heh, hev⟩ := step_zero R e hb hc v
    constructor
    · intro hv
      change (torusDualPathCrossings p).1 v + e.crossings.1 v = 0
      rw [hph hv, heh hv, zero_add]
    · intro hv
      change (torusDualPathCrossings p).2 v + e.crossings.2 v = 0
      rw [hpv hv, hev hv, zero_add]

private theorem near_horizontal (q a : ℤ × ℤ)
    (hq : IsIntegerCellNear q a) (hr : IsIntegerCellNear (q + (1, 0)) a)
    (haq : a ≠ q) (har : a ≠ q + (1, 0)) :
    (a.1 = q.1 ∨ a.1 = q.1 + 1) ∧ (a.2 = q.2 - 1 ∨ a.2 = q.2 + 1) := by
  obtain ⟨hx, hy⟩ := hq
  obtain ⟨hx', hy'⟩ := hr
  have hne : ¬ (a.1 = q.1 ∧ a.2 = q.2) := fun h => haq (Prod.ext h.1 h.2)
  have hne' : ¬ (a.1 = q.1 + 1 ∧ a.2 = q.2) :=
    fun h => har (Prod.ext (by simpa using h.1) (by simpa using h.2))
  simp only [Prod.fst_add, Prod.snd_add, add_zero] at hx' hy'
  have := abs_le.mp hx
  have := abs_le.mp hy
  have := abs_le.mp hx'
  have := abs_le.mp hy'
  constructor <;> omega

private theorem near_vertical (q a : ℤ × ℤ)
    (hq : IsIntegerCellNear q a) (hr : IsIntegerCellNear (q + (0, 1)) a)
    (haq : a ≠ q) (har : a ≠ q + (0, 1)) :
    (a.1 = q.1 - 1 ∨ a.1 = q.1 + 1) ∧ (a.2 = q.2 ∨ a.2 = q.2 + 1) := by
  obtain ⟨hx, hy⟩ := hq
  obtain ⟨hx', hy'⟩ := hr
  have hne : ¬ (a.1 = q.1 ∧ a.2 = q.2) := fun h => haq (Prod.ext h.1 h.2)
  have hne' : ¬ (a.1 = q.1 ∧ a.2 = q.2 + 1) :=
    fun h => har (Prod.ext (by simpa using h.1) (by simpa using h.2))
  simp only [Prod.fst_add, Prod.snd_add, add_zero] at hx' hy'
  have := abs_le.mp hx
  have := abs_le.mp hy
  have := abs_le.mp hx'
  have := abs_le.mp hy'
  constructor <;> omega

omit [Fact (2 < width)] [Fact (2 < height)] in
private theorem forbidden_horizontal (R : Finset X) (q a : ℤ × ℤ)
    (ha : integerVertex a ∈ R)
    (hx : a.1 = q.1 ∨ a.1 = q.1 + 1) (hy : a.2 = q.2 - 1 ∨ a.2 = q.2 + 1) :
    integerVertex q ∈ torusIncidentDualPlaquettes R ∨
      ((integerVertex q : X).1, (integerVertex q : X).2 - 1) ∈ torusIncidentDualPlaquettes R := by
  rcases hx with hx | hx <;> rcases hy with hy | hy
  all_goals
    have hm := ha
    simp [integerVertex, hx, hy] at hm
    simp only [integerVertex, torusIncidentDualPlaquettes, Finset.mem_filter,
      Finset.mem_univ, true_and, sub_add_cancel]
    tauto

omit [Fact (2 < width)] [Fact (2 < height)] in
private theorem forbidden_vertical (R : Finset X) (q a : ℤ × ℤ)
    (ha : integerVertex a ∈ R)
    (hx : a.1 = q.1 - 1 ∨ a.1 = q.1 + 1) (hy : a.2 = q.2 ∨ a.2 = q.2 + 1) :
    integerVertex q ∈ torusIncidentDualPlaquettes R ∨
      ((integerVertex q : X).1 - 1, (integerVertex q : X).2) ∈ torusIncidentDualPlaquettes R := by
  rcases hx with hx | hx <;> rcases hy with hy | hy
  all_goals
    have hm := ha
    simp [integerVertex, hx, hy] at hm
    simp only [integerVertex, torusIncidentDualPlaquettes, Finset.mem_filter,
      Finset.mem_univ, true_and, sub_add_cancel]
    tauto

/-- The edge joining \(a\) and \(b\) meets a region exactly when one of its endpoints lies in it. -/
theorem incident_ofAdj (R : Finset X) {a b : X} (h : (Γₜ).Adj a b) :
    IsRegionIncidentEdge R (ManyBody.Edge.ofAdj h) ↔ a ∈ R ∨ b ∈ R := by
  rcases ManyBody.Edge.ofAdj_endpoints h with h | h
  · simp only [IsRegionIncidentEdge, h.1, h.2]
  · simp only [IsRegionIncidentEdge, h.1, h.2, or_comm]

/-- An actually avoiding native path has identity ordered-edge insertion on
every physical bond incident to the observation region. This uses only the
computed forbidden plaquettes and actual crossing counts. Source: SCP10,
Definition 6.13 and Lemma 6.14. -/
theorem torusDualFlux_graphLabels_eq_one_on_incident_of_avoids {G : Type*} [Group G]
    (R : Finset X) {s t : X} (p : TorusDualPath s t)
    (hp : ∀ v ∈ (torusDualPathGraphWalk p).support, v ∉ torusIncidentDualPlaquettes R)
    (g : G) :
    ∀ f : Edge (Γₜ), IsRegionIncidentEdge R f →
      torusGraphRegularLabels (torusDualFluxLabels g p).1 (torusDualFluxLabels g p).2 f = 1 := by
  have hh (v : X) (hv : v ∈ R ∨ (v.1 + 1, v.2) ∈ R) :
      (torusDualFluxLabels g p).1 v = 1 := by
    have hB : v ∈ torusIncidentDualPlaquettes R := by
      simp only [torusIncidentDualPlaquettes, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hv.elim Or.inl (fun h => Or.inr (Or.inl h))
    have hz := (path_zero R p hp v).1 (Or.inl hB)
    simp only [torusDualFluxLabels, torusFluxPowerLabels, hz, zpow_zero]
  have hv (v : X) (hv : v ∈ R ∨ (v.1, v.2 + 1) ∈ R) :
      (torusDualFluxLabels g p).2 v = 1 := by
    have hB : v ∈ torusIncidentDualPlaquettes R := by
      simp only [torusIncidentDualPlaquettes, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hv.elim Or.inl (fun h => Or.inr (Or.inr (Or.inl h)))
    have hz := (path_zero R p hp v).2 (Or.inl hB)
    simp only [torusDualFluxLabels, torusFluxPowerLabels, hz, zpow_zero]
  intro f hf
  obtain ⟨z, rfl⟩ := torusEdgeEquiv.surjective f
  rcases z with v | v
  · change torusGraphRegularLabels (torusDualFluxLabels g p).1
      (torusDualFluxLabels g p).2 (torusRightEdge v) = 1
    have hi := (incident_ofAdj R (torusGraph_adj_right v.1 v.2)).mp hf
    unfold torusGraphRegularLabels
    rw [show torusEdgeEquiv.symm (torusRightEdge v) = Sum.inl v from
      torusEdgeEquiv.symm_apply_apply (Sum.inl v)]
    simp only [hh v hi, inv_one, ite_self]
  · change torusGraphRegularLabels (torusDualFluxLabels g p).1
      (torusDualFluxLabels g p).2 (torusUpEdge v) = 1
    have hi := (incident_ofAdj R (torusGraph_adj_up v.1 v.2)).mp hf
    unfold torusGraphRegularLabels
    rw [show torusEdgeEquiv.symm (torusUpEdge v) = Sum.inr v from
      torusEdgeEquiv.symm_apply_apply (Sum.inr v)]
    simp only [hv v hi, inv_one, ite_self]

private theorem right_transport {G : Type*} [Group G] (R : Finset X) (A : Finset (ℤ × ℤ))
    (hA : ∀ a ∈ A, integerVertex a ∈ R) {s t : X} (p : TorusDualPath s t)
    (hp : ∀ v ∈ (torusDualPathGraphWalk p).support, v ∉ torusIncidentDualPlaquettes R)
    (g : G) (q a : ℤ × ℤ) (ha : a ∈ A) (hq : q ∉ A) (hr : q + (1, 0) ∉ A)
    (hnq : IsIntegerCellNear q a) (hnr : IsIntegerCellNear (q + (1, 0)) a)
    (hΓ : (Γₜ).Adj (integerVertex q) (integerVertex (q + (1, 0)))) :
    regularDirectedTransport (v := integerVertex q) (w := integerVertex (q + (1, 0)))
      (torusGraphRegularLabels (torusDualFluxLabels g p).1
        (torusDualFluxLabels g p).2) hΓ = 1 := by
  obtain ⟨hx, hy⟩ := near_horizontal q a hnq hnr (fun h => hq (h ▸ ha))
    (fun h => hr (h ▸ ha))
  have hz := (path_zero R p hp (integerVertex q)).1 (forbidden_horizontal R q a (hA a ha) hx hy)
  have hu : (torusDualFluxLabels g p).1 (integerVertex q) = 1 := by
    simp only [torusDualFluxLabels, torusFluxPowerLabels, hz, zpow_zero]
  simp only [integerVertex, Prod.fst_add, Prod.snd_add, Int.cast_add, Int.cast_one,
    add_zero] at hΓ ⊢
  change torusNativeRightTransport _ (integerVertex q) = 1
  rw [torusNativeRightTransport_torusGraphRegularLabels, hu]

private theorem up_transport {G : Type*} [Group G] (R : Finset X) (A : Finset (ℤ × ℤ))
    (hA : ∀ a ∈ A, integerVertex a ∈ R) {s t : X} (p : TorusDualPath s t)
    (hp : ∀ v ∈ (torusDualPathGraphWalk p).support, v ∉ torusIncidentDualPlaquettes R)
    (g : G) (q a : ℤ × ℤ) (ha : a ∈ A) (hq : q ∉ A) (hr : q + (0, 1) ∉ A)
    (hnq : IsIntegerCellNear q a) (hnr : IsIntegerCellNear (q + (0, 1)) a)
    (hΓ : (Γₜ).Adj (integerVertex q) (integerVertex (q + (0, 1)))) :
    regularDirectedTransport (v := integerVertex q) (w := integerVertex (q + (0, 1)))
      (torusGraphRegularLabels (torusDualFluxLabels g p).1
        (torusDualFluxLabels g p).2) hΓ = 1 := by
  obtain ⟨hx, hy⟩ := near_vertical q a hnq hnr (fun h => hq (h ▸ ha))
    (fun h => hr (h ▸ ha))
  have hz := (path_zero R p hp (integerVertex q)).2 (forbidden_vertical R q a (hA a ha) hx hy)
  have hu : (torusDualFluxLabels g p).2 (integerVertex q) = 1 := by
    simp only [torusDualFluxLabels, torusFluxPowerLabels, hz, zpow_zero]
  simp only [integerVertex, Prod.fst_add, Prod.snd_add, Int.cast_add, Int.cast_one,
    add_zero] at hΓ ⊢
  change torusNativeUpTransport _ (integerVertex q) = 1
  rw [torusNativeUpTransport_torusGraphRegularLabels, hu, inv_one]

/-- A native dual path avoiding every plaquette with an observed corner has
identity group transport on every edge of a genuine exterior integer collar.
No centrality, gauge or desired transport equality is supplied. Local geometry
for SCP10, Theorem 6.9 and Lemma 6.14. -/
theorem torusDualFlux_transport_eq_one_on_integerExteriorCollar {G : Type*} [Group G]
    (R : Finset X) (A : Finset (ℤ × ℤ))
    (hA : ∀ a ∈ A, ((a.1 : ZMod width), (a.2 : ZMod height)) ∈ R)
    {s t : X} (p : TorusDualPath s t)
    (hp : ∀ v ∈ (torusDualPathGraphWalk p).support, v ∉ torusIncidentDualPlaquettes R)
    (g : G) {q r : integerExteriorBand A} (h : (integerExteriorCollarGraph A).Adj q r)
    (hΓ : (Γₜ).Adj ((q.val.1 : ZMod width), (q.val.2 : ZMod height))
      ((r.val.1 : ZMod width), (r.val.2 : ZMod height))) :
    regularDirectedTransport
      (v := ((q.val.1 : ZMod width), (q.val.2 : ZMod height)))
      (w := ((r.val.1 : ZMod width), (r.val.2 : ZMod height)))
      (torusGraphRegularLabels (torusDualFluxLabels g p).1
        (torusDualFluxLabels g p).2) hΓ = 1 := by
  rcases q with ⟨q, hq⟩
  rcases r with ⟨r, hr⟩
  obtain ⟨hstep, a, ha, hnq, hnr⟩ := h
  obtain ⟨_, d, hd, he⟩ := (SimpleGraph.addCayley_adj' _ q r).mp hstep
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hd
  rcases hd with rfl | rfl
  · rcases he with he | he
    · subst r
      exact right_transport R A hA p hp g q a ha hq.1 hr.1 hnq hnr hΓ
    · subst q
      have ht := right_transport R A hA p hp g r a ha hr.1 hq.1 hnr hnq hΓ.symm
      apply (regularDirectedTransport_symm (v := integerVertex r)
        (w := integerVertex (r + (1, 0)))
        (torusGraphRegularLabels (torusDualFluxLabels g p).1
          (torusDualFluxLabels g p).2) hΓ.symm).trans
      simpa only [inv_one] using congrArg (fun z : G => z⁻¹) ht
  · rcases he with he | he
    · subst r
      exact up_transport R A hA p hp g q a ha hq.1 hr.1 hnq hnr hΓ
    · subst q
      have ht := up_transport R A hA p hp g r a ha hr.1 hq.1 hnr hnq hΓ.symm
      apply (regularDirectedTransport_symm (v := integerVertex r)
        (w := integerVertex (r + (0, 1)))
        (torusGraphRegularLabels (torusDualFluxLabels g p).1
          (torusDualFluxLabels g p).2) hΓ.symm).trans
      simpa only [inv_one] using congrArg (fun z : G => z⁻¹) ht

private theorem integer_adj {q r : ℤ × ℤ}
    (h : (SimpleGraph.addCayley {(1, 0), (0, 1)}).Adj q r) :
    (Γₜ).Adj (integerVertex q) (integerVertex r) := by
  obtain ⟨_, d, hd, he⟩ := (SimpleGraph.addCayley_adj' _ q r).mp h
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hd
  rcases hd with rfl | rfl
  · rcases he with he | he
    · subst r
      simpa [integerVertex] using torusGraph_adj_right
        (q.1 : ZMod width) (q.2 : ZMod height)
    · subst q
      simpa [integerVertex] using (torusGraph_adj_right
        (r.1 : ZMod width) (r.2 : ZMod height)).symm
  · rcases he with he | he
    · subst r
      simpa [integerVertex] using torusGraph_adj_up
        (q.1 : ZMod width) (q.2 : ZMod height)
    · subst q
      simpa [integerVertex] using (torusGraph_adj_up
        (r.1 : ZMod width) (r.2 : ZMod height)).symm

private def collarProjection (R : Finset X) (L : {v // v ∈ R} → ℤ × ℤ)
    (hπ : ∀ x ∈ integerExteriorCollar (Finset.univ.image L),
      torusRealProjection width height x ∉ torusRegionRealization R) :
    integerExteriorBand (Finset.univ.image L) → {v : X // v ∈ Finset.univ \ R} := fun q =>
  ⟨integerVertex q.val, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
    intro hv
    apply hπ (integerCellCenter q.val)
      ((integerCellCenter_mem_exteriorCollar_iff _ _).mpr q.property)
    simpa only [integerVertex, torusVertexPoint_intCast, integerCellCenter] using
      torusVertexPoint_mem_torusRegionRealization R (integerVertex q.val) hv⟩⟩

private theorem boundary_lifts (R : Finset X) (L : {v // v ∈ R} → ℤ × ℤ)
    (hL : IsTorusRegionIntegerLift R L)
    (hπ : ∀ x ∈ integerExteriorCollar (Finset.univ.image L),
      torusRealProjection width height x ∉ torusRegionRealization R)
    (v : {v : X // v ∈ Finset.univ \ R}) (hv : ∃ w ∈ R, (Γₜ).Adj v.val w) :
    ∃ q : integerExteriorBand (Finset.univ.image L), collarProjection R L hπ q = v := by
  obtain ⟨w, hw, h⟩ := hv
  obtain ⟨b, hb, hc, _⟩ := exists_exterior_integerUnitStep_of_isTorusRegionIntegerLift
    hL ⟨w, hw⟩ v.val (Finset.mem_sdiff.mp v.property).2 h.symm
  have hcollar : integerCellCenter b ∈ integerExteriorCollar (Finset.univ.image L) := by
    simpa only [integerExteriorCollar, integerCellCenter,
      integerClosedCellUnion_image_eq_torusRegionPlanarRealization] using hc
  refine ⟨⟨b, (integerCellCenter_mem_exteriorCollar_iff _ _).mp hcollar⟩, ?_⟩
  exact Subtype.ext hb

/-- The actual exterior collar supplies an untwisted complementary component
containing every complementary boundary endpoint of a simply connected physical
region. Only avoidance of the computed four-corner forbidden plaquettes is
assumed about the native path. The component, root and untwisted edges are
derived, without centrality or a density premise. Source: SCP10, Theorem 6.9
and Lemma 6.14, exterior-block construction. -/
theorem exists_torusFlux_untwisted_boundary_component {G : Type*} [Group G]
    (R : Finset X) (hSC : IsSimplyConnected (torusRegionRealization R))
    {s t : X} (p : TorusDualPath s t)
    (hp : ∀ v ∈ (torusDualPathGraphWalk p).support, v ∉ torusIncidentDualPlaquettes R)
    (g : G) :
    ∃ (U : SimpleGraph {v : X // v ∈ Finset.univ \ R})
      (hU : U ≤ (Γₜ).induce ((Finset.univ \ R : Finset X) : Set X))
      (o : {v : X // v ∈ Finset.univ \ R}),
      (∀ {v w} (h : U.Adj v w), regularDirectedTransport (v := v.val) (w := w.val)
        (torusGraphRegularLabels (torusDualFluxLabels g p).1
          (torusDualFluxLabels g p).2) (hU h) = 1) ∧
      ∀ v : {v : X // v ∈ Finset.univ \ R},
        (∃ w ∈ R, (Γₜ).Adj v.val w) → U.Reachable o v := by
  classical
  obtain ⟨L, hL, hA, hπ⟩ :=
    exists_integerLift_simplyConnected_exteriorCollar_of_isSimplyConnected R hSC
  let A := Finset.univ.image L
  let C := integerExteriorCollarGraph A
  have hC : C.Connected := integerExteriorCollarGraph_connected_of_isSimplyConnected A hA
  let f := collarProjection R L hπ
  let U := C.map f
  have hU : U ≤ (Γₜ).induce ((Finset.univ \ R : Finset X) : Set X) := by
    intro v w hvw
    obtain ⟨_, q, r, hqr, rfl, rfl⟩ := hvw
    exact integer_adj hqr.1
  let F : C →g U := {
    toFun := f
    map_rel' := by
      intro q r h
      have hne : f q ≠ f r := by
        intro he
        exact (integer_adj h.1).ne (congrArg Subtype.val he)
      exact SimpleGraph.map_adj_apply' h hne }
  obtain ⟨q₀⟩ := hC.nonempty
  have hOcc : ∀ a ∈ A, ((a.1 : ZMod width), (a.2 : ZMod height)) ∈ R := by
    intro a ha
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp ha
    simpa only [hL.1 v] using v.property
  refine ⟨U, hU, f q₀, ?_, ?_⟩
  · intro v w h
    obtain ⟨_, q, r, hqr, rfl, rfl⟩ := h
    exact torusDualFlux_transport_eq_one_on_integerExteriorCollar
      R A hOcc p hp g hqr (integer_adj hqr.1)
  · intro v hv
    obtain ⟨q, hq⟩ := boundary_lifts R L hL hπ v hv
    obtain ⟨walk⟩ := hC.preconnected q₀ q
    have hreach := (walk.map F).reachable
    change U.Reachable (f q₀) (f q) at hreach
    exact hq ▸ hreach

end TNLean.PEPS
