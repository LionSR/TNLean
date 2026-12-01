/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.PEPS.Graph.Walk.SquareDualHomotopyAvoidance
import TNLean.PEPS.Injectivity.FluxString.SquareOpenFluxDeformation
import TNLean.PEPS.Injectivity.FluxString.SquareOpenFluxDetection
import TNLean.PEPS.Injectivity.Regular.RegularTorusSite

/-!
# Open-square vacuum reduced densities with arbitrary distant perimeter boundaries

Derives open-square vacuum reduced-density equality on `(W + 1) × (H + 1)` for closed regular
`G`-isometric square graphs and arbitrary distant correlated perimeter boundary tensors
(`squareOpenBoundaryState`), using `SquareDualHomotopyAvoidance` and `SquareOpenFluxDeformation`.

Source: Schuch, Cirac, and Pérez-García (SCP10), arXiv:1001.3807v3, Definition 6.13
and Lemma 6.14, local source lines 2166–2214.
-/

noncomputable section
open scoped BigOperators Matrix ComplexOrder
open ManyBody (Edge SquareLatticeVertex squareLatticeGraph squareLatticeRightEdge
  squareLatticeUpEdge IsHorizontalSquareLatticeEdge IsVerticalSquareLatticeEdge
  horizontalSquareLatticeEdge_coords verticalSquareLatticeEdge_coords
  squareLatticeEdge_horizontal_or_vertical IsRegionIncidentEdge IsRegionBoundaryEdge)

namespace TNLean.PEPS
open DependentBondNetwork TNLean.Network.DependentBondNetwork

private abbrev SqV (W H : ℕ) := SquareLatticeVertex (W + 1) (H + 1)
private abbrev SqT (W H d : ℕ) (G : Type*) := SqV W H → G → G → G → G → Fin d → ℂ
private abbrev SqOpenBdy (W H : ℕ) :=
  RegionBoundaryEndpoint (squareOpenTail (W := W) (H := H)) squareOpenHead (squareOpenSiteSet W H)

section ClosedGraphOpenSquareDensity
private theorem square_zeroCrossing_transport_eq_one {W H : ℕ} {G : Type*} [Group G]
    {a b : SquarePlaquette W H} (q : SquareDualPath a b) (g : G) {v w : SqV W H}
    (h : (squareDualZeroCrossingGraph q).Adj v w) :
    regularDirectedTransport (squareGraphEdgeLabels (squareDualFluxLabels g q)) h.1 = 1 := by
  wlog hlt : v.1.1 + v.2.1 < w.1.1 + w.2.1 generalizing v w
  · rw [regularDirectedTransport_symm _ h.1.symm, this h.symm (by
      rcases h.1 with ⟨hy, hx | hx⟩ | ⟨hx, hy | hy⟩ <;> simp_all <;> omega), inv_one]
  have hfwd (e : Edge (squareLatticeGraph (W + 1) (H + 1))) (hv : v = e.1.1) (hw : w = e.1.2)
      (he : squareGraphEdgeLabels (squareDualFluxLabels g q) e = 1) :
      regularDirectedTransport (squareGraphEdgeLabels (squareDualFluxLabels g q)) h.1 = 1 := by
    subst hv hw; rw [regularDirectedTransport_of_lt _ e.2.2 e.2.1, he]
  rcases h.1 with ⟨hy, hx | hx⟩ | ⟨hx, hy | hy⟩
  · let x : Fin W := ⟨v.1.1, by have := w.1.2; omega⟩
    have hv : v = (x.castSucc, v.2) := Prod.ext (Fin.ext rfl) rfl
    have hw : w = (x.succ, v.2) := Prod.ext (Fin.ext hx.symm) hy.symm
    exact hfwd (squareLatticeRightEdge x.1 v.2.1 (by omega) v.2.2) hv hw (by
      rw [squareGraphEdgeLabels_rightEdge]; simp [squareDualFluxLabels, squareFluxPowerLabels,
        h.2.1 x v.2 (Or.inl ⟨hv, hw⟩)])
  · omega
  · let y : Fin H := ⟨v.2.1, by have := w.2.2; omega⟩
    have hv : v = (v.1, y.castSucc) := Prod.ext rfl (Fin.ext rfl)
    have hw : w = (v.1, y.succ) := Prod.ext hx.symm (Fin.ext hy.symm)
    exact hfwd (squareLatticeUpEdge v.1.1 y.1 v.1.2 (by omega)) hv hw (by
      rw [squareGraphEdgeLabels_upEdge]; simp [squareDualFluxLabels, squareFluxPowerLabels,
        h.2.2 v.1 y (Or.inl ⟨hv, hw⟩)])
  · omega
private theorem nonempty_squareBoundaryEdge {W H : ℕ} (R : Finset (SqV W H)) (hRne : R.Nonempty)
    (hRint : ∀ v ∈ R, v ∈ squareInteriorVertices W H) :
    Nonempty {e : Edge (squareLatticeGraph (W + 1) (H + 1)) // IsRegionBoundaryEdge R e} := by
  obtain ⟨v, hv, hmin⟩ := R.exists_min_image (fun v => v.1.1) hRne
  have hv0 : 0 < v.1.1 := (hRint v hv).1
  let e := squareLatticeRightEdge (width := W + 1) (height := H + 1)
    (v.1.1 - 1) v.2.1 (by omega) v.2.2
  exact ⟨⟨e, Or.inr ⟨fun h => by
      have := hmin _ h; simp only [e, squareLatticeRightEdge] at this; omega,
    (Prod.ext (Fin.ext (by simp only [e, squareLatticeRightEdge]; omega)) rfl :
      e.1.2 = v) ▸ hv⟩⟩⟩
section ClosedGraphMain
variable {W H : ℕ} {G : Type*} [Group G] [Fintype G] {d : ℕ}
  (a : (v : SquareLatticeVertex (W + 1) (H + 1)) →
    (IncidentEdge (squareLatticeGraph (W + 1) (H + 1)) v → G) → Fin d → ℂ)
  (ha : ∀ v, IsGIsometric
    (regularLegRepresentation (IncidentEdge (squareLatticeGraph (W + 1) (H + 1)) v))
    (regularSiteMap (a v)))
include ha
/-- **Unconditional open-square closed-graph vacuum reduced density:** derives an avoiding
simple detour and connected zero-crossing complement on any connected simply connected interior
region `R` with strictly interior simply connected dual collar excluding both endpoints.
Source: SCP10, arXiv:1001.3807v3, Lemma 6.14. -/
theorem squareFlux_normalized_density_eq_vacuum_of_isSimplyConnected
    (R : Finset (SquareLatticeVertex (W + 1) (H + 1)))
    (hR : ((squareLatticeGraph (W + 1) (H + 1)).induce
      (R : Set (SquareLatticeVertex (W + 1) (H + 1)))).Connected)
    (hRSC : IsSimplyConnected (squareCellRealization R))
    (hBint : ∀ q ∈ squareIncidentDualPlaquettes R,
      0 < q.1.1 ∧ q.1.1 + 1 < W ∧ 0 < q.2.1 ∧ q.2.1 + 1 < H)
    (hBSC : IsSimplyConnected (squareCellRealization (squareIncidentDualPlaquettes R)))
    (g : G) {p₀ p₁ : SquarePlaquette W H} (p : SquareDualPath p₀ p₁)
    (hp₀ : p₀ ∉ squareIncidentDualPlaquettes R)
    (hp₁ : p₁ ∉ squareIncidentDualPlaquettes R) :
    let M := regularPhysicalCutMatrix
      (regularTwistedSite a (squareGraphEdgeLabels (squareDualFluxLabels g p))) R
    let M₀ := regularPhysicalCutMatrix a R
    M ≠ 0 ∧ M₀ ≠ 0 ∧ (M * M.conjTranspose).trace⁻¹ • (M * M.conjTranspose) =
      (M₀ * M₀.conjTranspose).trace⁻¹ • (M₀ * M₀.conjTranspose) := by
  have hRint := squareInterior_of_incident_interior R (Fin.pos p₀.1) (Fin.pos p₀.2) hBint
  have hS := squareLatticeGraph_compl_connected_of_isSimplyConnected R (fun v hv =>
    let ⟨h1, h2, h3, h4⟩ := hRint v hv
    ⟨h1, Nat.succ_lt_succ h2, h3, Nat.succ_lt_succ h4⟩) hRSC
  have hB := nonempty_squareBoundaryEdge R (let ⟨v⟩ := hR.nonempty; ⟨v.1, v.2⟩) hRint
  obtain ⟨q, _, hnodup, havoid, hh, hv⟩ :=
    exists_squareDualPath_zero_crossings_on_incident R hBint hBSC p hp₀ hp₁
  have hUconn :=
    squareDualZeroCrossingGraph_compl_connected_of_simple_avoiding R hS q hnodup havoid
  obtain ⟨o⟩ := hUconn.nonempty
  rw [show regularPhysicalCutMatrix
      (regularTwistedSite a (squareGraphEdgeLabels (squareDualFluxLabels g p))) R =
      regularPhysicalCutMatrix
        (regularTwistedSite a (squareGraphEdgeLabels (squareDualFluxLabels g q))) R by
    ext σ τ; exact sameState_squareDualFlux a
      (fun v _ k η s => (ha v).toIsGInjective.regularSiteMap_translation k η s) g p q
      (assembleRegionσ R σ τ)]
  refine squareAvoidingFlux_normalized_density_eq_vacuum a ha g q R hR hS hB
    ((squareDualZeroCrossingGraph q).induce ((Finset.univ \ R : Finset _) : Set _))
    (fun _ _ (h : (squareDualZeroCrossingGraph q).Adj _ _) => h.1) o
    (fun {_ _} h => square_zeroCrossing_transport_eq_one q g h)
    (fun v _ => hUconn.preconnected o v) fun e he => ?_
  classical
  by_cases hor : IsHorizontalSquareLatticeEdge e
  · have hc := horizontalSquareLatticeEdge_coords e hor
    let x : Fin W := ⟨e.1.1.1.1, by have := e.1.2.1.2; omega⟩
    simp only [squareGraphEdgeLabels, hor, ↓reduceDIte, squareDualFluxLabels,
      squareFluxPowerLabels]
    rw [hh (x, e.1.1.2) (by rwa [show (x.castSucc, e.1.1.2) = e.1.1 from
      Prod.ext (Fin.ext rfl) rfl, show (x.succ, e.1.1.2) = e.1.2 from
      Prod.ext (Fin.ext hc.2) hc.1]), zpow_zero]
  · have hc := verticalSquareLatticeEdge_coords e
      ((squareLatticeEdge_horizontal_or_vertical e).resolve_left hor)
    let y : Fin H := ⟨e.1.1.2.1, by have := e.1.2.2.2; omega⟩
    simp only [squareGraphEdgeLabels, hor, ↓reduceDIte, squareDualFluxLabels,
      squareFluxPowerLabels]
    rw [hv (e.1.1.1, y) (by rwa [show (e.1.1.1, y.castSucc) = e.1.1 from
      Prod.ext rfl (Fin.ext rfl), show (e.1.1.1, y.succ) = e.1.2 from
      Prod.ext hc.1 (Fin.ext hc.2)]), zpow_zero, inv_one]

/-- **Admissible-envelope closed-graph vacuum density:** passes open-square vacuum density and
cut nonvanishing to any `R ⊆ S` of an admissible envelope `S`. Source: SCP10, Lemma 6.14. -/
theorem squareFlux_normalized_density_eq_vacuum_of_subset_isSimplyConnected
    (R S : Finset (SquareLatticeVertex (W + 1) (H + 1))) (hRS : R ⊆ S)
    (hS : ((squareLatticeGraph (W + 1) (H + 1)).induce
      (S : Set (SquareLatticeVertex (W + 1) (H + 1)))).Connected)
    (hSSC : IsSimplyConnected (squareCellRealization S))
    (hBint : ∀ q ∈ squareIncidentDualPlaquettes S,
      0 < q.1.1 ∧ q.1.1 + 1 < W ∧ 0 < q.2.1 ∧ q.2.1 + 1 < H)
    (hBSC : IsSimplyConnected (squareCellRealization (squareIncidentDualPlaquettes S)))
    (g : G) {p₀ p₁ : SquarePlaquette W H} (p : SquareDualPath p₀ p₁)
    (hp₀ : p₀ ∉ squareIncidentDualPlaquettes S)
    (hp₁ : p₁ ∉ squareIncidentDualPlaquettes S) :
    let M := regularPhysicalCutMatrix
      (regularTwistedSite a (squareGraphEdgeLabels (squareDualFluxLabels g p))) R
    let M₀ := regularPhysicalCutMatrix a R
    M ≠ 0 ∧ M₀ ≠ 0 ∧ (M * M.conjTranspose).trace⁻¹ • (M * M.conjTranspose) =
      (M₀ * M₀.conjTranspose).trace⁻¹ • (M₀ * M₀.conjTranspose) := by
  obtain ⟨h1, h2, h3⟩ := squareFlux_normalized_density_eq_vacuum_of_isSimplyConnected
    a ha S hS hSSC hBint hBSC g p hp₀ hp₁
  exact ⟨(regionPhysicalCutMatrix_ne_zero_iff _ R).mpr
      ((regionPhysicalCutMatrix_ne_zero_iff _ S).mp h1),
    (regionPhysicalCutMatrix_ne_zero_iff _ R).mpr
      ((regionPhysicalCutMatrix_ne_zero_iff _ S).mp h2),
    regionPhysicalCutMatrix_normalized_reduced_eq_of_subset _ _ hRS h3⟩
end ClosedGraphMain
end ClosedGraphOpenSquareDensity

section OpenBoundaryDistantVacuumDensity
variable {W H : ℕ} {G : Type*} [Group G] {d : ℕ}
private def squareOpenBondTwist (u : SquareBondLabels W H G) : SquareOpenBond W H → G
  | .horiz e => u.1 e | .vert e => u.2 e | _ => 1
private theorem squareOpenBondTwist_one (e : SquareOpenBond W H) :
    squareOpenBondTwist (1 : SquareBondLabels W H G) e = 1 := by cases e <;> rfl
private def squareOpenSiteConfig (u : SquareBondLabels W H G) (ξ : SquareOpenBond W H → G)
    (v : SqV W H) :
    LocalConfig (squareOpenTail (W := W) (H := H)) squareOpenHead (fun _ => G) (some v) :=
  fun p => if p.1.2 then squareOpenBondTwist u p.1.1 * ξ p.1.1 else ξ p.1.1
private def squareOpenSiteEval (A : SqT W H d G) (u : SquareBondLabels W H G)
    (ξ : SquareOpenBond W H → G) (v : SqV W H) (s : Fin d) : ℂ :=
  let c := squareLocalTupleEquiv v (squareOpenSiteConfig u ξ v)
  A v c.1 c.2.1 c.2.2.1 c.2.2.2 s
private def openSiteProd (A : SqT W H d G) (R : Finset (SqV W H))
    (ξ : SquareOpenBond W H → G) (σ : RegionPhysicalConfig (d := d) R) : ℂ :=
  ∏ v : {v // v ∈ R}, squareOpenSiteEval A 1 ξ v.1 (σ v)
private def isBdy (e : SquareOpenBond W H) : Prop :=
  squareOpenTail e = none ∨ squareOpenHead e = none
private theorem isBdy_of_mem_bdy (p : SqOpenBdy W H) : isBdy p.1.1 := by
  rcases p with ⟨⟨e, b⟩, _, hOut⟩
  cases b <;> simp only [endpointVertex, Bool.not_false, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte, squareOpenSiteSet, Set.mem_range, not_exists] at hOut
  · right; cases h : squareOpenHead e <;> [rfl; exact absurd h.symm (hOut _)]
  · left; cases h : squareOpenTail e <;> [rfl; exact absurd h.symm (hOut _)]
private theorem none_notMem_siteSet : (none : Option (SqV W H)) ∉ squareOpenSiteSet W H := by
  simp [squareOpenSiteSet]
private def bdyPort : (e : SquareOpenBond W H) → isBdy e → SqOpenBdy W H
  | .horiz _, h | .vert _, h => by simp [isBdy, squareOpenTail, squareOpenHead] at h
  | .leftBdy y, _ => ⟨(.leftBdy y, true), ⟨⟨_, rfl⟩, none_notMem_siteSet⟩⟩
  | .rightBdy y, _ => ⟨(.rightBdy y, false), ⟨⟨_, rfl⟩, none_notMem_siteSet⟩⟩
  | .topBdy x, _ => ⟨(.topBdy x, true), ⟨⟨_, rfl⟩, none_notMem_siteSet⟩⟩
  | .bottomBdy x, _ => ⟨(.bottomBdy x, false), ⟨⟨_, rfl⟩, none_notMem_siteSet⟩⟩
open Classical in
private def bdySplitEquiv :
    (SquareOpenBond W H → G) ≃
      (SqOpenBdy W H → G) × ({e : SquareOpenBond W H // ¬ isBdy e} → G) where
  toFun ξ := (fun p => ξ p.1.1, fun e => ξ e.1)
  invFun t e := if h : isBdy e then t.1 (bdyPort e h) else t.2 ⟨e, h⟩
  left_inv ξ := by funext e; cases e <;> simp [isBdy, bdyPort, squareOpenTail, squareOpenHead]
  right_inv := fun ⟨θ, η⟩ => by
    refine Prod.ext ?_ (by funext ⟨e, h⟩; simp [h])
    funext ⟨⟨e, b⟩, hIn, hOut⟩; cases e <;> cases b
    all_goals simp only [endpointVertex, Bool.false_eq_true, Bool.not_false, Bool.not_true,
      ↓reduceIte, squareOpenTail, squareOpenHead, squareOpenSiteSet, Set.mem_range,
      exists_apply_eq_apply, reduceCtorEq, exists_false, not_true_eq_false] at hIn hOut
    all_goals simp [isBdy, bdyPort, squareOpenTail, squareOpenHead]
private def bondTouches (R : Finset (SqV W H)) (e : SquareOpenBond W H) : Prop :=
  (∃ v ∈ R, squareOpenTail e = some v) ∨ (∃ v ∈ R, squareOpenHead e = some v)
private def bondIn (R : Finset (SqV W H)) (e : SquareOpenBond W H) : Prop :=
  (∃ v ∈ R, squareOpenTail e = some v) ∧ (∃ v ∈ R, squareOpenHead e = some v)
private theorem not_isBdy_of_bondTouches {R : Finset (SqV W H)}
    (hRint : ∀ v ∈ R, v ∈ squareInteriorVertices W H) {e : SquareOpenBond W H}
    (hT : bondTouches R e) : ¬ isBdy e := by
  cases e with
  | horiz _ | vert _ => simp [isBdy, squareOpenTail, squareOpenHead]
  | leftBdy _ | rightBdy _ | topBdy _ | bottomBdy _ =>
    rcases hT with ⟨v, hv, h⟩ | ⟨v, hv, h⟩ <;>
      simp only [squareOpenTail, squareOpenHead, reduceCtorEq, Option.some.injEq] at h
    subst h; simpa [squareInteriorVertices] using hRint _ hv
private theorem bondTouches_of_incident {R : Finset (SqV W H)} {v : SqV W H} (hv : v ∈ R)
    (p : IncidentEndpoint (squareOpenTail (W := W) (H := H)) squareOpenHead (some v)) :
    bondTouches R p.1.1 := by
  cases hb : p.1.2 <;> [left; right] <;> exact ⟨v, hv, by simpa [endpointVertex, hb] using p.2⟩
private theorem openSiteProd_congr (A : SqT W H d G) {R : Finset (SqV W H)}
    (ξ ξ' : SquareOpenBond W H → G) (h : ∀ e, bondTouches R e → ξ e = ξ' e)
    (σ : RegionPhysicalConfig (d := d) R) : openSiteProd A R ξ σ = openSiteProd A R ξ' σ :=
  Finset.prod_congr rfl fun v _ => by
    simp only [squareOpenSiteEval, show squareOpenSiteConfig (1 : SquareBondLabels W H G) ξ v.1 =
      squareOpenSiteConfig 1 ξ' v.1 by
        funext p; simp [squareOpenSiteConfig, h p.1.1 (bondTouches_of_incident v.2 p)]]
private def centralizerSubgroup (u : SquareBondLabels W H G) (R : Finset (SqV W H)) :
    Subgroup G where
  carrier := {g | ∀ e : SquareOpenBond W H, ¬ bondTouches R e →
    squareOpenBondTwist u e * g = g * squareOpenBondTwist u e}
  mul_mem' {a b} ha hb e he := by rw [← mul_assoc, ha e he, mul_assoc, hb e he, ← mul_assoc]
  one_mem' _ _ := by simp
  inv_mem' {a} ha e he := by
    simpa only [mul_assoc, mul_inv_cancel, mul_one, inv_mul_cancel_left] using
      congrArg (fun z => a⁻¹ * z * a⁻¹) (ha e he).symm
private theorem exists_compl_endpoint_of_not_bondIn {u : SquareBondLabels W H G}
    {R : Finset (SqV W H)} (hRint : ∀ v ∈ R, v ∈ squareInteriorVertices W H)
    (hu : ∀ e : SquareOpenBond W H, bondTouches R e → squareOpenBondTwist u e = 1)
    (e : SquareOpenBond W H) (hNotIn : ¬ bondIn R e) :
    (∃ v, v ∉ R ∧ squareOpenTail e = some v) ∨
      (∃ v, v ∉ R ∧ squareOpenHead e = some v ∧ squareOpenBondTwist u e = 1) := by
  have hint {v} (h : v ∉ squareInteriorVertices W H) : v ∉ R := fun hv => h (hRint _ hv)
  cases e with
  | horiz f =>
    by_cases ht : (f.1.castSucc, f.2) ∈ R
    · exact Or.inr ⟨_, fun hh => hNotIn ⟨⟨_, ht, rfl⟩, ⟨_, hh, rfl⟩⟩,
        rfl, hu _ (Or.inl ⟨_, ht, rfl⟩)⟩
    · exact Or.inl ⟨_, ht, rfl⟩
  | vert f =>
    by_cases ht : (f.1, f.2.succ) ∈ R
    · exact Or.inr ⟨_, fun hh => hNotIn ⟨⟨_, ht, rfl⟩, ⟨_, hh, rfl⟩⟩,
        rfl, hu _ (Or.inl ⟨_, ht, rfl⟩)⟩
    · exact Or.inl ⟨_, ht, rfl⟩
  | leftBdy y => exact Or.inr ⟨(0, y), hint (by simp [squareInteriorVertices]), rfl, rfl⟩
  | rightBdy y => exact Or.inl ⟨(Fin.last W, y), hint (by simp [squareInteriorVertices]), rfl⟩
  | topBdy x => exact Or.inr ⟨_, hint (by simp [squareInteriorVertices]), rfl, rfl⟩
  | bottomBdy x => exact Or.inl ⟨(x, 0), hint (by simp [squareInteriorVertices]), rfl⟩
private theorem exists_openBond_of_squareAdj {a b : SqV W H}
    (h : (squareLatticeGraph (W + 1) (H + 1)).Adj a b) : ∃ e : SquareOpenBond W H,
      (squareOpenTail e = some a ∧ squareOpenHead e = some b) ∨
      (squareOpenTail e = some b ∧ squareOpenHead e = some a) := by
  wlog hlt : a.1.1 + a.2.1 < b.1.1 + b.2.1 generalizing a b
  · have hlt' : b.1.1 + b.2.1 < a.1.1 + a.2.1 := by
      rcases h with ⟨_, _ | _⟩ | ⟨_, _ | _⟩ <;> simp_all <;> omega
    exact (this h.symm hlt').imp fun _ => Or.symm
  rcases h with ⟨hy, hx | hx⟩ | ⟨hx, hy | hy⟩
  · exact ⟨.horiz (⟨a.1.1, by have := b.1.2; omega⟩, a.2), Or.inl
      ⟨congrArg some (Prod.ext (Fin.ext rfl) rfl), congrArg some (Prod.ext (Fin.ext hx) hy)⟩⟩
  · omega
  · exact ⟨.vert (a.1, ⟨a.2.1, by have := b.2.2; omega⟩), Or.inr
      ⟨congrArg some (Prod.ext hx (Fin.ext hy)), congrArg some (Prod.ext rfl (Fin.ext rfl))⟩⟩
  · omega
private theorem square_bondTouches_zero_of_crossings {R : Finset (SqV W H)}
    {a b : SquarePlaquette W H} (q : SquareDualPath a b) (g : G)
    (hh : ∀ f : SquareHorizBond W H,
      ((f.1.castSucc, f.2) ∈ R ∨ (f.1.succ, f.2) ∈ R) → (squareDualPathCrossings q).1 f = 0)
    (hv : ∀ f : SquareVertBond W H,
      ((f.1, f.2.castSucc) ∈ R ∨ (f.1, f.2.succ) ∈ R) →
        (squareDualPathCrossings q).2 f = 0) :
    ∀ e : SquareOpenBond W H, bondTouches R e →
      squareOpenBondTwist (squareDualFluxLabels g q) e = 1 := by
  intro e he; cases e with
  | horiz f => rcases he with ⟨_, hR, h⟩ | ⟨_, hR, h⟩ <;>
      simp only [squareOpenTail, squareOpenHead, Option.some.injEq] at h <;> subst h <;>
      simp [squareOpenBondTwist, squareDualFluxLabels, squareFluxPowerLabels, hh f (by tauto)]
  | vert f => rcases he with ⟨_, hR, h⟩ | ⟨_, hR, h⟩ <;>
      simp only [squareOpenTail, squareOpenHead, Option.some.injEq] at h <;> subst h <;>
      simp [squareOpenBondTwist, squareDualFluxLabels, squareFluxPowerLabels, hv f (by tauto)]
  | _ => rfl
variable [Fintype G]
open Classical in
private def bdyOverlap (Hsub : Subgroup G) (B : (SqOpenBdy W H → G) → ℂ) : ℂ :=
  ∑ g : Hsub, ∑ θ : SqOpenBdy W H → G, star (B (g.1 • θ)) * B θ
open Classical in
private theorem bdyOverlap_ne_zero_iff (Hsub : Subgroup G) (B : (SqOpenBdy W H → G) → ℂ) :
    bdyOverlap Hsub B ≠ 0 ↔
      ∃ θ : SqOpenBdy W H → G, ∑ k : Hsub, B (k.1 • θ) ≠ 0 := by
  have hnorm : (Fintype.card Hsub : ℂ) * bdyOverlap Hsub B =
      ∑ θ : SqOpenBdy W H → G, (Complex.normSq (∑ k : Hsub, B (k.1 • θ)) : ℂ) := by
    rw [bdyOverlap, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    have h1 : (∑ _ : Hsub, ∑ g : Hsub, ∑ θ, star (B (g.1 • θ)) * B θ) =
        ∑ k : Hsub, ∑ θ, ∑ g : Hsub, star (B ((g * k).1 • θ)) * B (k.1 • θ) :=
      Finset.sum_congr rfl fun k _ => (Finset.sum_congr rfl fun g _ => by
        let E : (SqOpenBdy W H → G) ≃ (SqOpenBdy W H → G) :=
          Equiv.piCongrRight fun _ => Equiv.mulLeft k.1
        rw [← E.sum_comp]; exact Finset.sum_congr rfl fun θ _ => by
          rw [show g.1 • E θ = (g * k).1 • θ by funext p; simp [E, mul_assoc]]; rfl).trans
        Finset.sum_comm
    rw [h1, Finset.sum_comm]; simp_rw [← Finset.sum_mul]
    refine Finset.sum_congr rfl fun θ _ => ?_
    have hs (k : Hsub) :
        (∑ g : Hsub, star (B ((g * k).1 • θ))) = star (∑ h : Hsub, B (h.1 • θ)) := by
      rw [star_sum]; exact Equiv.sum_comp (Equiv.mulRight k) fun h : Hsub => star (B (h.1 • θ))
    simp_rw [hs, ← Finset.mul_sum]; exact Complex.normSq_eq_conj_mul_self.symm
  rw [← mul_ne_zero_iff_left (Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := Hsub))), hnorm,
    ← Complex.ofReal_sum, Complex.ofReal_ne_zero, ne_eq,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Complex.normSq_nonneg _)]; simp
private theorem bdyOverlap_ne_zero_of_top (Hsub : Subgroup G) (B : (SqOpenBdy W H → G) → ℂ)
    (htop : bdyOverlap (⊤ : Subgroup G) B ≠ 0) : bdyOverlap Hsub B ≠ 0 := by
  classical
  obtain ⟨θ, hθ⟩ := (bdyOverlap_ne_zero_iff (⊤ : Subgroup G) B).mp htop
  rw [bdyOverlap_ne_zero_iff]; by_contra hall; push Not at hall
  have h0 : (Fintype.card Hsub : ℂ) * ∑ g : (⊤ : Subgroup G), B (g.1 • θ) = 0 := by
    rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    have h1 : (∑ _ : Hsub, ∑ g : (⊤ : Subgroup G), B (g.1 • θ)) =
        ∑ k : Hsub, ∑ g : (⊤ : Subgroup G), B (k.1 • (g.1 • θ)) :=
      Finset.sum_congr rfl fun k _ => by
        let kt : (⊤ : Subgroup G) := ⟨k.1, Subgroup.mem_top _⟩
        rw [← Equiv.sum_comp (Equiv.mulLeft kt) (fun g : (⊤ : Subgroup G) => B (g.1 • θ))]
        exact Finset.sum_congr rfl fun g _ => by
          rw [show (Equiv.mulLeft kt g).1 • θ = k.1 • (g.1 • θ) by
            funext p; simp [kt, mul_assoc]]
    rw [h1, Finset.sum_comm]; exact Finset.sum_eq_zero fun g _ => hall (g.1 • θ)
  exact hθ ((mul_eq_zero.mp h0).resolve_left (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
variable [DecidableEq G]
/-- Global physical state vector of the open `(W + 1) × (H + 1)` square-lattice PEPS
with left-regular internal bond labels `u` and an arbitrary (possibly correlated)
perimeter boundary tensor `B`. Source: SCP10, arXiv:1001.3807v3, lines 2166–2214. -/
def squareOpenBoundaryState
    (A : SquareLatticeVertex (W + 1) (H + 1) → G → G → G → G → Fin d → ℂ)
    (u : SquareBondLabels W H G)
    (B : (RegionBoundaryEndpoint (squareOpenTail (W := W) (H := H)) squareOpenHead
      (squareOpenSiteSet W H) → G) → ℂ)
    (σ : SquareLatticeVertex (W + 1) (H + 1) → Fin d) : ℂ :=
  squareOpenBoundaryContraction A σ (squareOpenBondMatrices (leftRegularMatrix G) u) B

private theorem squareOpenBoundaryState_eq_sum_bond (A : SqT W H d G)
    (u : SquareBondLabels W H G) (B : (SqOpenBdy W H → G) → ℂ) (σ : SqV W H → Fin d) :
    squareOpenBoundaryState A u B σ =
      ∑ ξ : SquareOpenBond W H → G,
        B (fun p => ξ p.1.1) * ∏ v, squareOpenSiteEval A u ξ v (σ v) := by
  classical
  unfold squareOpenBoundaryState squareOpenBoundaryContraction squareOpenCoefficient
    openCoefficient; simp_rw [Finset.mul_sum]; rw [← Fintype.sum_prod_type']
  let embed (ξ : SquareOpenBond W H → G) : (SqOpenBdy W H → G) × RegionSiteConfig
      (squareOpenTail (W := W) (H := H)) squareOpenHead (squareOpenSiteSet W H) (V := G) :=
    (fun p => ξ p.1.1, fun _ p =>
      if p.1.2 then squareOpenBondTwist u p.1.1 * ξ p.1.1 else ξ p.1.1)
  let extract (θ : SqOpenBdy W H → G) (η : RegionSiteConfig (squareOpenTail (W := W) (H := H))
      squareOpenHead (squareOpenSiteSet W H) (V := G)) : SquareOpenBond W H → G
    | .horiz f => η ⟨some (f.1.castSucc, f.2), ⟨_, rfl⟩⟩ ⟨(.horiz f, false), rfl⟩
    | .vert f => η ⟨some (f.1, f.2.succ), ⟨_, rfl⟩⟩ ⟨(.vert f, false), rfl⟩
    | .leftBdy y => θ (bdyPort (.leftBdy y) (Or.inl rfl))
    | .rightBdy y => θ (bdyPort (.rightBdy y) (Or.inr rfl))
    | .topBdy x => θ (bdyPort (.topBdy x) (Or.inl rfl))
    | .bottomBdy x => θ (bdyPort (.bottomBdy x) (Or.inr rfl))
  have hnone := none_notMem_siteSet (W := W) (H := H)
  refine (Fintype.sum_of_injective embed (Function.LeftInverse.injective
    (g := fun p => extract p.1 p.2) fun ξ => by funext e; cases e <;> rfl) _ _ ?_ ?_).symm
  · rintro ⟨θ, η⟩ hnot; by_contra hne
    have heach (e : SquareOpenBond W H) : openBondFactor squareOpenTail squareOpenHead
        (squareOpenSiteSet W H) (squareOpenBondMatrices (leftRegularMatrix G) u) θ η e ≠ 0 :=
      fun hz => hne (by rw [Finset.prod_eq_zero (Finset.mem_univ e) hz, zero_mul, mul_zero])
    apply hnot ⟨extract θ η, Prod.ext ?_ ?_⟩
    · funext ⟨⟨e, b⟩, hIn, hOut⟩; cases e <;> cases b
      all_goals simp only [endpointVertex, Bool.false_eq_true, Bool.not_false, Bool.not_true,
        ↓reduceIte, squareOpenTail, squareOpenHead, squareOpenSiteSet, Set.mem_range,
        exists_apply_eq_apply, reduceCtorEq, exists_false, not_true_eq_false] at hIn hOut
      all_goals rfl
    · funext ⟨v, hv⟩ ⟨⟨e, b⟩, hp⟩; have hfe := heach e; cases e <;> cases b
      all_goals simp only [endpointVertex, Bool.false_eq_true, ↓reduceIte, squareOpenTail,
        squareOpenHead] at hp
      all_goals try exact (hnone (hp ▸ hv)).elim
      all_goals
        subst hp; simp only [openBondFactor, squareOpenTail, squareOpenHead, squareOpenSiteSet,
          Set.mem_range, exists_apply_eq_apply, reduceCtorEq, exists_false, ↓reduceDIte,
          squareOpenBondMatrices, leftRegularMatrix_apply] at hfe
        split_ifs at hfe with heq
        · first | rfl | (simp only [embed, squareOpenBondTwist, extract, bdyPort, one_mul,
            ↓reduceIte, Bool.false_eq_true]; exact heq.symm)
        · simp_all
  · intro ξ
    have hprod : (∏ e : SquareOpenBond W H, openBondFactor squareOpenTail squareOpenHead
        (squareOpenSiteSet W H) (squareOpenBondMatrices (leftRegularMatrix G) u)
        (embed ξ).1 (embed ξ).2 e) = 1 := Finset.prod_eq_one fun e _ => by
      cases e <;> simp [openBondFactor, squareOpenTail, squareOpenHead, squareOpenSiteSet,
        squareOpenBondMatrices, leftRegularMatrix_apply, embed, squareOpenBondTwist]
    let E : SqV W H ≃ squareOpenSiteSet W H := ⟨fun v => ⟨some v, ⟨v, rfl⟩⟩, fun v =>
      match h : v.1 with | some x => x | none => absurd (h ▸ v.2) hnone,
      fun _ => rfl, fun ⟨_, ⟨_, rfl⟩⟩ => rfl⟩
    rw [hprod, one_mul, ← E.prod_comp]; rfl
private theorem openCut_reduced_entry (A : SqT W H d G) (c : SqV W H → ℝ)
    (hgram : ∀ (v : SqV W H) (η θ : G × G × G × G),
      (∑ s : Fin d, star (A v η.1 η.2.1 η.2.2.1 η.2.2.2 s) *
          A v θ.1 θ.2.1 θ.2.2.1 θ.2.2.2 s) =
        ((c v : ℂ) / (Fintype.card G : ℂ)) * ∑ g : G, if η = g • θ then 1 else 0)
    (u : SquareBondLabels W H G) (B : (SqOpenBdy W H → G) → ℂ) (R : Finset (SqV W H))
    (hu : ∀ e, bondTouches R e → squareOpenBondTwist u e = 1)
    (σ₁ σ₂ : RegionPhysicalConfig (d := d) R) :
    (regionPhysicalCutMatrix (squareOpenBoundaryState A u B) R *
      (regionPhysicalCutMatrix (squareOpenBoundaryState A u B) R).conjTranspose) σ₁ σ₂ =
    (∏ v : {v // v ∈ Finset.univ \ R}, ((c v.1 : ℂ) / (Fintype.card G : ℂ))) *
    ∑ ξ₁ : SquareOpenBond W H → G, ∑ ξ₂ : SquareOpenBond W H → G,
      B (fun p => ξ₁ p.1.1) * star (B (fun p => ξ₂ p.1.1)) *
      openSiteProd A R ξ₁ σ₁ * star (openSiteProd A R ξ₂ σ₂) *
      ∏ v : {v // v ∈ Finset.univ \ R}, ∑ g : G,
        if squareLocalTupleEquiv v.1 (squareOpenSiteConfig u ξ₂ v.1) =
          g • squareLocalTupleEquiv v.1 (squareOpenSiteConfig u ξ₁ v.1)
        then (1 : ℂ) else 0 := by
  have hsplit (ξ : SquareOpenBond W H → G) (σ : RegionPhysicalConfig (d := d) R)
      (τ : RegionPhysicalConfig (d := d) (Finset.univ \ R)) :
      (∏ v, squareOpenSiteEval A u ξ v (assembleRegionσ R σ τ v)) = openSiteProd A R ξ σ *
        ∏ v : {v // v ∈ Finset.univ \ R}, squareOpenSiteEval A u ξ v.1 (τ v) := by
    rw [← Finset.prod_mul_prod_compl R]; congr 1
    · rw [← Finset.prod_coe_sort R, openSiteProd]
      exact Finset.prod_congr rfl fun v _ => by
        simp only [assembleRegionσ, v.2, ↓reduceDIte, squareOpenSiteEval,
          show squareOpenSiteConfig u ξ v.1 = squareOpenSiteConfig 1 ξ v.1 by
            funext p; simp [squareOpenSiteConfig, hu p.1.1 (bondTouches_of_incident v.2 p),
              squareOpenBondTwist_one]]
    · rw [Finset.compl_eq_univ_sdiff, ← Finset.prod_coe_sort (Finset.univ \ R)]
      exact Finset.prod_congr rfl fun v _ => by simp [assembleRegionσ, (Finset.mem_sdiff.mp v.2).2]
  rw [Matrix.mul_apply]; simp only [Matrix.conjTranspose_apply, regionPhysicalCutMatrix,
    squareOpenBoundaryState_eq_sum_bond, hsplit, star_sum]
  simp_rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun ξ₁ _ => ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun ξ₂ _ => ?_
  let f₁ (v : {v // v ∈ Finset.univ \ R}) (s : Fin d) := squareOpenSiteEval A u ξ₁ v.1 s
  let f₂ (v : {v // v ∈ Finset.univ \ R}) (s : Fin d) := squareOpenSiteEval A u ξ₂ v.1 s
  have hterm (τ : RegionPhysicalConfig (d := d) (Finset.univ \ R)) :
      B (fun p => ξ₁ p.1.1) * (openSiteProd A R ξ₁ σ₁ * ∏ v, f₁ v (τ v)) *
        star (B (fun p => ξ₂ p.1.1) * (openSiteProd A R ξ₂ σ₂ * ∏ v, f₂ v (τ v))) =
      B (fun p => ξ₁ p.1.1) * star (B (fun p => ξ₂ p.1.1)) * openSiteProd A R ξ₁ σ₁ *
        star (openSiteProd A R ξ₂ σ₂) * ∏ v, star (f₂ v (τ v)) * f₁ v (τ v) := by
    simp only [star_mul', star_prod, Finset.prod_mul_distrib]; ring
  rw [Finset.sum_congr rfl fun τ _ => hterm τ, ← Finset.mul_sum]
  rw [← Fintype.prod_sum (f := fun v s => star (f₂ v s) * f₁ v s)]
  simp_rw [f₁, f₂, squareOpenSiteEval, hgram, Finset.prod_mul_distrib]; ring
open Classical in
private def replaceIn (R : Finset (SqV W H)) (ξ : SquareOpenBond W H → G)
    (ξIn : {e : SquareOpenBond W H // bondIn R e} → G) : SquareOpenBond W H → G :=
  fun e => if h : bondIn R e then ξIn ⟨e, h⟩ else ξ e
open Classical in
private def universalBulkMatrix (A : SqT W H d G) (R : Finset (SqV W H)) :
    Matrix (RegionPhysicalConfig (d := d) R) (RegionPhysicalConfig (d := d) R) ℂ :=
  fun σ₁ σ₂ => ∑ η : {e : SquareOpenBond W H // ¬ isBdy e} → G,
    ∑ ξIn : {e : SquareOpenBond W H // bondIn R e} → G,
      openSiteProd A R (bdySplitEquiv.symm (fun _ => 1, η)) σ₁ *
      star (openSiteProd A R (replaceIn R (bdySplitEquiv.symm (fun _ => 1, η)) ξIn) σ₂)
private theorem universalBulkMatrix_trace_ne_zero (A : SqT W H d G)
    (hA : ∀ v, IsGIsometric (torusLegRep (leftRegularMatrix G)) (siteMap (A v)))
    (R : Finset (SqV W H)) : (universalBulkMatrix A R).trace ≠ 0 := by
  classical
  choose c hc hgram using fun v => (hA v).exists_torusRegularSiteGram
  let e0 (η : {e : SquareOpenBond W H // ¬ isBdy e} → G) :=
    bdySplitEquiv.symm (fun _ => (1 : G), η)
  let f (η) (ξIn : {e : SquareOpenBond W H // bondIn R e} → G) : ℝ :=
    ∏ v : {v // v ∈ R}, (c v.1 / (Fintype.card G : ℝ)) *
      ∑ g : G, if squareLocalTupleEquiv v.1 (squareOpenSiteConfig (1 : SquareBondLabels W H G)
          (replaceIn R (e0 η) ξIn) v.1) =
        g • squareLocalTupleEquiv v.1 (squareOpenSiteConfig (1 : SquareBondLabels W H G)
          (e0 η) v.1) then (1 : ℝ) else 0
  have hf_nn (η ξIn) : 0 ≤ f η ξIn := Finset.prod_nonneg fun v _ => mul_nonneg
    (div_nonneg (hc v.1).le (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ => by split_ifs <;> simp)
  rw [show (universalBulkMatrix A R).trace = ((∑ η, ∑ ξIn, f η ξIn : ℝ) : ℂ) by
    simp only [Matrix.trace, Matrix.diag_apply, universalBulkMatrix]; rw [Finset.sum_comm]
    push_cast; refine Finset.sum_congr rfl fun η _ => Finset.sum_comm.trans <|
      Finset.sum_congr rfl fun ξIn _ => ?_
    simp_rw [openSiteProd, star_prod, ← Finset.prod_mul_distrib, mul_comm (squareOpenSiteEval ..)]
    convert (Fintype.prod_sum (f := fun (v : {v // v ∈ R}) (s : Fin d) =>
      star (squareOpenSiteEval A 1 (replaceIn R (e0 η) ξIn) v.1 s) *
      squareOpenSiteEval A 1 (e0 η) v.1 s)).symm.trans ?_
    simp_rw [squareOpenSiteEval, hgram]; push_cast [f]
    exact Finset.prod_congr rfl fun _ _ =>
      congrArg _ (Finset.sum_congr rfl fun _ _ => by split_ifs <;> simp), Complex.ofReal_ne_zero]
  refine ne_of_gt (Finset.sum_pos' (fun η _ => Finset.sum_nonneg fun ξIn _ => hf_nn η ξIn)
    ⟨fun _ => 1, Finset.mem_univ _, Finset.sum_pos' (fun ξIn _ => hf_nn _ ξIn)
      ⟨fun _ => 1, Finset.mem_univ _, Finset.prod_pos fun v _ =>
        mul_pos (div_pos (hc v.1) (Nat.cast_pos.mpr Fintype.card_pos))
          (Finset.sum_pos' (fun _ _ => by split_ifs <;> norm_num) ⟨1, Finset.mem_univ _, by
            simp [show replaceIn R (e0 (fun _ => 1)) (fun _ => 1) = e0 (fun _ => 1) by
              funext e; simp only [replaceIn, e0, bdySplitEquiv, Equiv.coe_fn_symm_mk]
              split_ifs <;> rfl]⟩)⟩⟩)
private theorem openCut_reduced_eq_smul_bulk (A : SqT W H d G)
    (hA : ∀ v, IsGIsometric (torusLegRep (leftRegularMatrix G)) (siteMap (A v)))
    (u : SquareBondLabels W H G) (B : (SqOpenBdy W H → G) → ℂ) (R : Finset (SqV W H))
    (hRint : ∀ v ∈ R, v ∈ squareInteriorVertices W H)
    (hu : ∀ e : SquareOpenBond W H, bondTouches R e → squareOpenBondTwist u e = 1)
    (Δ : SimpleGraph (SqV W H)) (hΔ : Δ ≤ squareLatticeGraph (W + 1) (H + 1))
    (hΔconn : (Δ.induce ((Finset.univ \ R : Finset _) : Set _)).Connected)
    (hΔu : ∀ (e : SquareOpenBond W H) (t h : SqV W H), squareOpenTail e = some t →
      squareOpenHead e = some h → Δ.Adj t h → squareOpenBondTwist u e = 1) :
    ∃ C : ℝ, 0 < C ∧
      let M := regionPhysicalCutMatrix (squareOpenBoundaryState A u B) R
      M * M.conjTranspose = ((C : ℂ) * bdyOverlap (centralizerSubgroup u R) B) •
        universalBulkMatrix A R := by
  classical
  choose c hc hgram using fun v => (hA v).exists_torusRegularSiteGram
  let C : ℝ := ∏ v : {v // v ∈ Finset.univ \ R}, (c v.1 / (Fintype.card G : ℝ))
  refine ⟨C, Finset.prod_pos fun v _ =>
    div_pos (hc v.1) (Nat.cast_pos.mpr Fintype.card_pos), ?_⟩
  ext σ₁ σ₂
  rw [openCut_reduced_entry A c hgram u B R hu σ₁ σ₂, Matrix.smul_apply, smul_eq_mul]
  let compat (q : {v // v ∈ Finset.univ \ R} → G) (ξ₂ ξ₁ : SquareOpenBond W H → G) :=
    ∀ v, squareLocalTupleEquiv v.1 (squareOpenSiteConfig u ξ₂ v.1) =
      q v • squareLocalTupleEquiv v.1 (squareOpenSiteConfig u ξ₁ v.1)
  obtain ⟨v₀⟩ := hΔconn.nonempty
  have hcompat_iff (q) (ξ₂ ξ₁) : compat q ξ₂ ξ₁ ↔ ∃ g : centralizerSubgroup u R,
      (∀ v, q v = g.1) ∧ ∀ e, ¬ bondIn R e → ξ₂ e = g.1 * ξ₁ e := by
    have hpt : compat q ξ₂ ξ₁ ↔ ∀ (v : {v // v ∈ Finset.univ \ R})
        (p : IncidentEndpoint (squareOpenTail (W := W) (H := H)) squareOpenHead (some v.1)),
        squareOpenSiteConfig u ξ₂ v.1 p = q v * squareOpenSiteConfig u ξ₁ v.1 p :=
      forall_congr' fun v => by
        have hsmul : q v • squareLocalTupleEquiv v.1 (squareOpenSiteConfig u ξ₁ v.1) =
            squareLocalTupleEquiv v.1 (fun p => q v * squareOpenSiteConfig u ξ₁ v.1 p) := rfl
        rw [hsmul, (squareLocalTupleEquiv v.1).injective.eq_iff, funext_iff]
    rw [hpt]; constructor
    · intro h
      have hedge (e) (t h_ : SqV W H) (ht : squareOpenTail e = some t)
          (hh : squareOpenHead e = some h_) (htc : t ∈ Finset.univ \ R)
          (hhc : h_ ∈ Finset.univ \ R) :
          squareOpenBondTwist u e * q ⟨t, htc⟩ = q ⟨h_, hhc⟩ * squareOpenBondTwist u e := by
        have h1 := h ⟨t, htc⟩ ⟨(e, false), by simp [endpointVertex, ht]⟩
        have h2 := h ⟨h_, hhc⟩ ⟨(e, true), by simp [endpointVertex, hh]⟩
        simp only [squareOpenSiteConfig, Bool.false_eq_true, ↓reduceIte] at h1 h2
        rw [h1, ← mul_assoc] at h2; exact mul_right_cancel (by simpa only [mul_assoc] using h2)
      have hconst (v : {v // v ∈ Finset.univ \ R}) : q v = q v₀ := by
        obtain ⟨w⟩ := hΔconn.preconnected v v₀
        induction w with
        | nil => rfl
        | @cons a b _ hadj _ ih =>
          refine Eq.trans ?_ ih
          obtain ⟨e, ⟨ht, hh⟩ | ⟨ht, hh⟩⟩ := exists_openBond_of_squareAdj (hΔ hadj)
          · simpa only [hΔu e a.1 b.1 ht hh hadj, one_mul, mul_one] using
              hedge e a.1 b.1 ht hh a.2 b.2
          · simpa only [hΔu e b.1 a.1 ht hh hadj.symm, one_mul, mul_one] using
              (hedge e b.1 a.1 ht hh b.2 a.2).symm
      have memC {v} (hv : v ∉ R) := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv⟩
      refine ⟨⟨q v₀, fun e he => by
        match ht : squareOpenTail e, hh : squareOpenHead e with
        | some t, some h_ =>
          have h' := hedge e t h_ ht hh (memC fun hR => he (Or.inl ⟨t, hR, ht⟩))
            (memC fun hR => he (Or.inr ⟨h_, hR, hh⟩))
          rw [hconst ⟨t, _⟩, hconst ⟨h_, _⟩] at h'; exact h'
        | none, _ | _, none => cases e <;> simp [squareOpenTail, squareOpenHead] at ht hh <;>
            simp [squareOpenBondTwist]⟩, hconst, fun e hNotIn => ?_⟩
      rcases exists_compl_endpoint_of_not_bondIn hRint hu e hNotIn with
        ⟨v, hv, ht⟩ | ⟨v, hv, hh, htw⟩
      · simpa only [squareOpenSiteConfig, Bool.false_eq_true, ↓reduceIte, hconst] using
          h ⟨v, memC hv⟩ ⟨(e, false), by simp [endpointVertex, ht]⟩
      · simpa only [squareOpenSiteConfig, ↓reduceIte, htw, one_mul, hconst] using
          h ⟨v, memC hv⟩ ⟨(e, true), by simp [endpointVertex, hh]⟩
    · rintro ⟨g, hq, hξ⟩ v p; rw [hq v]
      have hNotIn : ¬ bondIn R p.1.1 := by
        rintro ⟨⟨_, htR, ht⟩, ⟨_, hhR, hh⟩⟩
        have hvnot := (Finset.mem_sdiff.mp v.2).2; have hp := p.2
        cases hb : p.1.2 <;> simp_all [endpointVertex]
      by_cases hT : bondTouches R p.1.1
      · cases hb : p.1.2 <;> simp [squareOpenSiteConfig, hb, hu p.1.1 hT, hξ p.1.1 hNotIn]
      · cases hb : p.1.2
        · simp [squareOpenSiteConfig, hb, hξ p.1.1 hNotIn]
        · simp only [squareOpenSiteConfig, hb, ↓reduceIte, hξ p.1.1 hNotIn]
          rw [← mul_assoc, g.2 p.1.1 hT, mul_assoc]
  have hprod_eq (ξ₁ ξ₂ : SquareOpenBond W H → G) :
      (∏ v : {v // v ∈ Finset.univ \ R}, ∑ g : G,
        if squareLocalTupleEquiv v.1 (squareOpenSiteConfig u ξ₂ v.1) =
          g • squareLocalTupleEquiv v.1 (squareOpenSiteConfig u ξ₁ v.1)
        then (1 : ℂ) else 0) =
      ∑ g : centralizerSubgroup u R,
        if ∀ e, ¬ bondIn R e → ξ₂ e = g.1 * ξ₁ e then (1 : ℂ) else 0 := by
    rw [Fintype.prod_sum]
    trans ∑ q : {v // v ∈ Finset.univ \ R} → G, if compat q ξ₂ ξ₁ then (1 : ℂ) else 0
    · refine Finset.sum_congr rfl fun q _ => ?_; by_cases hc : compat q ξ₂ ξ₁
      · simp only [hc, ↓reduceIte]; exact Finset.prod_eq_one fun v _ => by simp [hc v]
      · simp only [hc, ↓reduceIte]; dsimp only [compat] at hc; push Not at hc
        obtain ⟨v, hv⟩ := hc; exact Finset.prod_eq_zero (i := v) (by simp) (by simp [hv])
    refine (Fintype.sum_of_injective (fun g : centralizerSubgroup u R =>
      fun _ : {v // v ∈ Finset.univ \ R} => g.1)
      (fun _ _ h => Subtype.ext (congrFun h v₀)) _ _ ?_ ?_).symm
    · intro q hq; split_ifs with hc
      · obtain ⟨g, hg, _⟩ := (hcompat_iff q ξ₂ ξ₁).mp hc
        exact (hq ⟨g, (funext hg).symm⟩).elim
      · rfl
    · intro g; refine if_congr ?_ rfl rfl; rw [hcompat_iff]
      exact ⟨fun hξ => ⟨g, fun _ => rfl, hξ⟩,
        fun ⟨g', hg', hξ⟩ => (Subtype.ext (hg' v₀).symm : g' = g) ▸ hξ⟩
  rw [show (∏ v : {v // v ∈ Finset.univ \ R}, ((c v.1 : ℂ) / (Fintype.card G : ℂ))) =
    (C : ℂ) by simp [C], mul_assoc]; congr 1; simp_rw [hprod_eq, Finset.mul_sum]
  let term (ξ₁ ξ₂ : SquareOpenBond W H → G) : ℂ := B (fun p => ξ₁ p.1.1) *
    star (B (fun p => ξ₂ p.1.1)) * openSiteProd A R ξ₁ σ₁ *
    star (openSiteProd A R ξ₂ σ₂)
  rw [show (∑ ξ₁, ∑ ξ₂, ∑ g : centralizerSubgroup u R, term ξ₁ ξ₂ *
        if ∀ e, ¬ bondIn R e → ξ₂ e = g.1 * ξ₁ e then (1 : ℂ) else 0) =
      ∑ g : centralizerSubgroup u R, ∑ ξ₁, ∑ ξ₂, term ξ₁ ξ₂ *
        if ∀ e, ¬ bondIn R e → ξ₂ e = g.1 * ξ₁ e then (1 : ℂ) else 0 from
      (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm,
    bdyOverlap, Finset.sum_mul]
  refine Finset.sum_congr rfl fun g _ => ?_
  have hξ₂_sum (ξ₁ : SquareOpenBond W H → G) : (∑ ξ₂, term ξ₁ ξ₂ *
      if ∀ e, ¬ bondIn R e → ξ₂ e = g.1 * ξ₁ e then (1 : ℂ) else 0) =
      star (B (g.1 • fun p => ξ₁ p.1.1)) * B (fun p => ξ₁ p.1.1) *
      ∑ ξIn : {e : SquareOpenBond W H // bondIn R e} → G,
        openSiteProd A R ξ₁ σ₁ * star (openSiteProd A R (replaceIn R ξ₁ ξIn) σ₂) := by
    let S := Equiv.piEquivPiSubtypeProd (bondIn R) (fun _ : SquareOpenBond W H => G)
    rw [← S.symm.sum_comp, Fintype.sum_prod_type]
    have hcond (ξIn : {e // bondIn R e} → G) (ξOut : {e // ¬ bondIn R e} → G) :
        (∀ e, ¬ bondIn R e → S.symm (ξIn, ξOut) e = g.1 * ξ₁ e) ↔
          ξOut = fun e => g.1 * ξ₁ e.1 :=
      ⟨fun h => funext fun ⟨e, he⟩ => by simpa [S, he] using h e he,
        by rintro rfl e he; simp [S, he]⟩
    simp only [hcond, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    let E : ({e // bondIn R e} → G) ≃ ({e // bondIn R e} → G) :=
      Equiv.piCongrRight fun _ => Equiv.mulLeft g.1
    rw [← E.sum_comp, Finset.mul_sum]; refine Finset.sum_congr rfl fun ξIn _ => ?_
    rw [show S.symm (E ξIn, fun e => g.1 * ξ₁ e.1) = g.1 • replaceIn R ξ₁ ξIn by
      funext e; by_cases h : bondIn R e <;> simp [S, E, replaceIn, h]]
    have hbdy : (fun p : SqOpenBdy W H => (g.1 • replaceIn R ξ₁ ξIn) p.1.1) =
        g.1 • fun p => ξ₁ p.1.1 := funext fun p => by
      simp [replaceIn, show ¬ bondIn R p.1.1 from fun h =>
        not_isBdy_of_bondTouches hRint (Or.inl h.1) (isBdy_of_mem_bdy p)]
    have htr : openSiteProd A R (g.1 • replaceIn R ξ₁ ξIn) σ₂ =
        openSiteProd A R (replaceIn R ξ₁ ξIn) σ₂ := Finset.prod_congr rfl fun v _ => by
      unfold squareOpenSiteEval; rw [show squareOpenSiteConfig (1 : SquareBondLabels W H G)
        (g.1 • replaceIn R ξ₁ ξIn) v.1 = fun p => g.1 * squareOpenSiteConfig
        (1 : SquareBondLabels W H G) (replaceIn R ξ₁ ξIn) v.1 p by
          funext p; simp [squareOpenSiteConfig, squareOpenBondTwist_one]]
      exact (hA v.1).torusRegularSite_translation g.1 _ _ _ _ (σ₂ v)
    simp only [term, hbdy, htr]; ring
  simp_rw [hξ₂_sum]
  rw [← bdySplitEquiv.symm.sum_comp, Fintype.sum_prod_type, universalBulkMatrix, Finset.sum_mul]
  refine Finset.sum_congr rfl fun θ _ => by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun η _ => ?_
    rw [show (fun p : SqOpenBdy W H => bdySplitEquiv.symm (θ, η) p.1.1) = θ from
      congrArg Prod.fst (bdySplitEquiv.right_inv (θ, η))]
    congr 1; refine Finset.sum_congr rfl fun ξIn _ => ?_
    rw [openSiteProd_congr A (bdySplitEquiv.symm (θ, η)) (bdySplitEquiv.symm (fun _ => 1, η))
        (fun e he => by simp [bdySplitEquiv, not_isBdy_of_bondTouches hRint he]) σ₁,
      openSiteProd_congr A (replaceIn R (bdySplitEquiv.symm (θ, η)) ξIn)
        (replaceIn R (bdySplitEquiv.symm (fun _ => 1, η)) ξIn)
        (fun e he => by simp [replaceIn, bdySplitEquiv, not_isBdy_of_bondTouches hRint he]) σ₂]
private theorem normalized_eq_of_smul_ne_zero {P Q : Type*} [Fintype P] [Fintype Q]
    (M : Matrix P Q ℂ) (K : Matrix P P ℂ) (c : ℂ) (hc : c ≠ 0) (hK : K.trace ≠ 0)
    (h : M * M.conjTranspose = c • K) : M ≠ 0 ∧
      (M * M.conjTranspose).trace⁻¹ • (M * M.conjTranspose) = K.trace⁻¹ • K := by
  have htr : (M * M.conjTranspose).trace = c * K.trace := by rw [h, Matrix.trace_smul, smul_eq_mul]
  exact ⟨fun hz => by
      rw [hz, Matrix.zero_mul, Matrix.trace_zero] at htr; exact mul_ne_zero hc hK htr.symm,
    by rw [htr, h, smul_smul, mul_inv_rev, mul_assoc, inv_mul_cancel₀ hc, mul_one]⟩
section OpenBoundaryMain
variable (A : SquareLatticeVertex (W + 1) (H + 1) → G → G → G → G → Fin d → ℂ)
  (hA : ∀ v, IsGIsometric (torusLegRep (leftRegularMatrix G)) (siteMap (A v)))
include hA
private theorem openCut_deform (R : Finset (SqV W H)) (g : G) {p₀ p₁ : SquarePlaquette W H}
    (p q : SquareDualPath p₀ p₁) (B : (SqOpenBdy W H → G) → ℂ) :
    regionPhysicalCutMatrix (squareOpenBoundaryState A (squareDualFluxLabels g p) B) R =
      regionPhysicalCutMatrix (squareOpenBoundaryState A (squareDualFluxLabels g q) B) R := by
  ext σ τ; exact (squareDualPath_correlatedBoundary_eq p q (leftRegularMatrix G) A
    (fun v _ => (hA v).invariant) (assembleRegionσ R σ τ) g B).symm
section OpenBoundaryFixedR
variable (R : Finset (SquareLatticeVertex (W + 1) (H + 1)))
  (hBint : ∀ q ∈ squareIncidentDualPlaquettes R,
    0 < q.1.1 ∧ q.1.1 + 1 < W ∧ 0 < q.2.1 ∧ q.2.1 + 1 < H)
  (hBSC : IsSimplyConnected (squareCellRealization (squareIncidentDualPlaquettes R)))
  (g : G) {p₀ p₁ : SquarePlaquette W H} (p : SquareDualPath p₀ p₁)
  (hp₀ : p₀ ∉ squareIncidentDualPlaquettes R)
  (hp₁ : p₁ ∉ squareIncidentDualPlaquettes R)
include hBint hBSC hp₀ hp₁
/-- **Open-boundary central flux vacuum reduced density:** any central flux string whose
endpoints lie outside a strictly interior simply connected dual collar leaves even the
unnormalized reduced density matrix on `R` equal to vacuum for every correlated perimeter
boundary tensor `B`. Source: SCP10, arXiv:1001.3807v3, Lemma 6.14, lines 2166–2214. -/
theorem squareOpenBoundaryState_centralFlux_reduced_eq_vacuum
    (hg : ∀ x : G, Commute g x)
    (B : (RegionBoundaryEndpoint (squareOpenTail (W := W) (H := H)) squareOpenHead
      (squareOpenSiteSet W H) → G) → ℂ) :
    let M := regionPhysicalCutMatrix (squareOpenBoundaryState A (squareDualFluxLabels g p) B) R
    let M₀ := regionPhysicalCutMatrix (squareOpenBoundaryState A 1 B) R
    M * M.conjTranspose = M₀ * M₀.conjTranspose ∧
      (M * M.conjTranspose).trace⁻¹ • (M * M.conjTranspose) =
        (M₀ * M₀.conjTranspose).trace⁻¹ • (M₀ * M₀.conjTranspose) := by
  suffices hred : _ from ⟨hred, by rw [hred]⟩
  choose c _ hgram using fun v => (hA v).exists_torusRegularSiteGram
  obtain ⟨q, _, _, _, hh, hv⟩ :=
    exists_squareDualPath_zero_crossings_on_incident R hBint hBSC p hp₀ hp₁
  rw [openCut_deform A hA R g p q B]; ext σ₁ σ₂
  rw [openCut_reduced_entry A c hgram _ B R
      (square_bondTouches_zero_of_crossings q g hh hv) σ₁ σ₂,
    openCut_reduced_entry A c hgram 1 B R (fun e _ => squareOpenBondTwist_one e) σ₁ σ₂]
  apply congrArg
    ((∏ v : {v // v ∈ Finset.univ \ R}, ((c v.1 : ℂ) / (Fintype.card G : ℂ))) * ·)
  refine Finset.sum_congr rfl fun ξ₁ _ => Finset.sum_congr rfl fun ξ₂ _ => congrArg _
    (Finset.prod_congr rfl fun v _ => Finset.sum_congr rfl fun k _ => if_congr ?_ rfl rfl)
  have hsmul (u' : SquareBondLabels W H G) (ξ : SquareOpenBond W H → G) :
      k • squareLocalTupleEquiv v.1 (squareOpenSiteConfig u' ξ v.1) =
        squareLocalTupleEquiv v.1 (fun pt => k * squareOpenSiteConfig u' ξ v.1 pt) := rfl
  rw [hsmul, hsmul, (squareLocalTupleEquiv v.1).injective.eq_iff,
    (squareLocalTupleEquiv v.1).injective.eq_iff, funext_iff, funext_iff]
  refine forall_congr' fun pt => ?_; cases hb : pt.1.2
  · simp [squareOpenSiteConfig, hb]
  · simp only [squareOpenSiteConfig, hb, ↓reduceIte, squareOpenBondTwist_one, one_mul]
    have hc : Commute (squareOpenBondTwist (squareDualFluxLabels g q) pt.1.1) k := by
      cases pt.1.1 with | horiz _ | vert _ => exact (hg k).zpow_left _ | _ => exact .one_left k
    rw [← mul_assoc, ← hc.eq, mul_assoc, mul_left_cancel_iff]

variable (hRSC : IsSimplyConnected (squareCellRealization R))
include hRSC

private theorem openFlux_and_vacuum_smul_bulk (B₁ B₂ : (SqOpenBdy W H → G) → ℂ) :
    ∃ (C₁ C₂ : ℝ) (Hsub : Subgroup G), 0 < C₁ ∧ 0 < C₂ ∧
      let M := regionPhysicalCutMatrix (squareOpenBoundaryState A (squareDualFluxLabels g p) B₁) R
      let M₀ := regionPhysicalCutMatrix (squareOpenBoundaryState A 1 B₂) R
      M * M.conjTranspose = ((C₁ : ℂ) * bdyOverlap Hsub B₁) • universalBulkMatrix A R ∧
      M₀ * M₀.conjTranspose =
        ((C₂ : ℂ) * bdyOverlap (⊤ : Subgroup G) B₂) • universalBulkMatrix A R := by
  have hRint := squareInterior_of_incident_interior R (Fin.pos p₀.1) (Fin.pos p₀.2) hBint
  have hS := squareLatticeGraph_compl_connected_of_isSimplyConnected R (fun v hv =>
    let ⟨h1, h2, h3, h4⟩ := hRint v hv
    ⟨h1, Nat.succ_lt_succ h2, h3, Nat.succ_lt_succ h4⟩) hRSC
  obtain ⟨q, _, hnodup, havoid, hh, hv⟩ :=
    exists_squareDualPath_zero_crossings_on_incident R hBint hBSC p hp₀ hp₁
  obtain ⟨C₁, hC₁, hred₁⟩ := openCut_reduced_eq_smul_bulk A hA
    (squareDualFluxLabels g q) B₁ R hRint (square_bondTouches_zero_of_crossings q g hh hv)
    (squareDualZeroCrossingGraph q) (fun _ _ h => h.1)
    (squareDualZeroCrossingGraph_compl_connected_of_simple_avoiding R hS q hnodup havoid)
    fun e t h_ ht hh hadj => by cases e with
      | horiz f => cases ht; cases hh; simp [squareOpenBondTwist, squareDualFluxLabels,
          squareFluxPowerLabels, hadj.2.1 f.1 f.2 (Or.inl ⟨rfl, rfl⟩)]
      | vert f => cases ht; cases hh; simp [squareOpenBondTwist, squareDualFluxLabels,
          squareFluxPowerLabels, hadj.2.2 f.1 f.2 (Or.inr ⟨rfl, rfl⟩)]
      | _ => rfl
  obtain ⟨C₂, hC₂, hred₂⟩ := openCut_reduced_eq_smul_bulk A hA 1 B₂ R hRint
    (fun e _ => squareOpenBondTwist_one e) (squareLatticeGraph (W + 1) (H + 1)) le_rfl hS
    (fun e _ _ _ _ _ => squareOpenBondTwist_one e)
  rw [show centralizerSubgroup (1 : SquareBondLabels W H G) R = ⊤ by
    ext x; simp [centralizerSubgroup, squareOpenBondTwist_one]] at hred₂
  exact ⟨C₁, C₂, centralizerSubgroup (squareDualFluxLabels g q) R, hC₁, hC₂,
    by rw [openCut_deform A hA R g p q B₁]; exact hred₁, hred₂⟩

/-- **Boundary-independent universal bulk density:** for any finite group `G`, bulk regular
`G`-isometric `A`, admissible interior `R`, and any distant perimeter boundary tensors `B₁, B₂`
with nonzero flux and vacuum states, their normalized reduced densities on `R` agree.
Source: SCP10, arXiv:1001.3807v3, lines 2166–2214. -/
theorem squareOpenBoundaryState_flux_density_eq_universal_of_ne_zero
    (B₁ B₂ : (RegionBoundaryEndpoint (squareOpenTail (W := W) (H := H)) squareOpenHead
      (squareOpenSiteSet W H) → G) → ℂ)
    (hB₁ : squareOpenBoundaryState A (squareDualFluxLabels g p) B₁ ≠ 0)
    (hB₂ : squareOpenBoundaryState A 1 B₂ ≠ 0) :
    let M := regionPhysicalCutMatrix (squareOpenBoundaryState A (squareDualFluxLabels g p) B₁) R
    let M₀ := regionPhysicalCutMatrix (squareOpenBoundaryState A 1 B₂) R
    M ≠ 0 ∧ M₀ ≠ 0 ∧ (M * M.conjTranspose).trace⁻¹ • (M * M.conjTranspose) =
      (M₀ * M₀.conjTranspose).trace⁻¹ • (M₀ * M₀.conjTranspose) := by
  obtain ⟨C₁, C₂, Hsub, _, _, hred₁, hred₂⟩ :=
    openFlux_and_vacuum_smul_bulk A hA R hBint hBSC g p hp₀ hp₁ hRSC B₁ B₂
  have hM₁ := (regionPhysicalCutMatrix_ne_zero_iff _ R).mpr hB₁
  have hM₂ := (regionPhysicalCutMatrix_ne_zero_iff _ R).mpr hB₂
  have htrK := universalBulkMatrix_trace_ne_zero A hA R
  have hnorm {ψ} (hM : regionPhysicalCutMatrix ψ R ≠ 0) {c : ℂ}
      (hr : regionPhysicalCutMatrix ψ R * (regionPhysicalCutMatrix ψ R)ᴴ =
        c • universalBulkMatrix A R) :=
    (normalized_eq_of_smul_ne_zero _ _ _ (fun hz => by
      rw [hz, zero_smul] at hr; exact hM (Matrix.self_mul_conjTranspose_eq_zero.mp hr)) htrK hr).2
  exact ⟨hM₁, hM₂, (hnorm hM₁ hred₁).trans (hnorm hM₂ hred₂).symm⟩

/-- **Open-boundary vacuum reduced density for arbitrary distant perimeter boundaries:** for any
finite group `G`, `g : G`, bulk regular `G`-isometric `A`, admissible interior `R`, and any
correlated perimeter boundary tensor `B` with `squareOpenBoundaryState A 1 B ≠ 0`, both cuts are
nonzero and their normalized reduced densities on `R` agree.
Source: SCP10, arXiv:1001.3807v3, Definition 6.13 and Lemma 6.14, lines 2166–2214. -/
theorem squareOpenBoundaryState_flux_normalized_density_eq_vacuum_of_isSimplyConnected
    (B : (RegionBoundaryEndpoint (squareOpenTail (W := W) (H := H)) squareOpenHead
      (squareOpenSiteSet W H) → G) → ℂ)
    (hvac : squareOpenBoundaryState A 1 B ≠ 0) :
    let M := regionPhysicalCutMatrix (squareOpenBoundaryState A (squareDualFluxLabels g p) B) R
    let M₀ := regionPhysicalCutMatrix (squareOpenBoundaryState A 1 B) R
    M ≠ 0 ∧ M₀ ≠ 0 ∧ (M * M.conjTranspose).trace⁻¹ • (M * M.conjTranspose) =
      (M₀ * M₀.conjTranspose).trace⁻¹ • (M₀ * M₀.conjTranspose) := by
  obtain ⟨C₁, _, Hsub, hC₁, _, hred₁, hred₂⟩ :=
    openFlux_and_vacuum_smul_bulk A hA R hBint hBSC g p hp₀ hp₁ hRSC B B
  have htop_ne : bdyOverlap (⊤ : Subgroup G) B ≠ 0 := fun hz => by
    rw [hz, mul_zero, zero_smul] at hred₂
    exact (regionPhysicalCutMatrix_ne_zero_iff _ R).mpr hvac
      (Matrix.self_mul_conjTranspose_eq_zero.mp hred₂)
  obtain ⟨hM₁, _⟩ := normalized_eq_of_smul_ne_zero _ _ _
    (mul_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hC₁))
      (bdyOverlap_ne_zero_of_top Hsub B htop_ne))
    (universalBulkMatrix_trace_ne_zero A hA R) hred₁
  exact squareOpenBoundaryState_flux_density_eq_universal_of_ne_zero A hA R hBint hBSC g p
    hp₀ hp₁ hRSC B B ((regionPhysicalCutMatrix_ne_zero_iff _ R).mp hM₁) hvac
end OpenBoundaryFixedR

/-- **Admissible-envelope open-boundary vacuum reduced density:** extends vacuum reduced-density
equality for arbitrary distant perimeter boundaries to any subregion `R ⊆ S` of an admissible
envelope `S`. Source: SCP10, arXiv:1001.3807v3, Lemma 6.14, lines 2166–2214. -/
theorem squareOpenBoundaryState_flux_normalized_density_eq_vacuum_of_subset_isSimplyConnected
    (R S : Finset (SquareLatticeVertex (W + 1) (H + 1))) (hRS : R ⊆ S)
    (hSSC : IsSimplyConnected (squareCellRealization S))
    (hBint : ∀ q ∈ squareIncidentDualPlaquettes S,
      0 < q.1.1 ∧ q.1.1 + 1 < W ∧ 0 < q.2.1 ∧ q.2.1 + 1 < H)
    (hBSC : IsSimplyConnected (squareCellRealization (squareIncidentDualPlaquettes S)))
    (g : G) {p₀ p₁ : SquarePlaquette W H} (p : SquareDualPath p₀ p₁)
    (hp₀ : p₀ ∉ squareIncidentDualPlaquettes S)
    (hp₁ : p₁ ∉ squareIncidentDualPlaquettes S)
    (B : (RegionBoundaryEndpoint (squareOpenTail (W := W) (H := H)) squareOpenHead
      (squareOpenSiteSet W H) → G) → ℂ)
    (hvac : squareOpenBoundaryState A 1 B ≠ 0) :
    let M := regionPhysicalCutMatrix (squareOpenBoundaryState A (squareDualFluxLabels g p) B) R
    let M₀ := regionPhysicalCutMatrix (squareOpenBoundaryState A 1 B) R
    M ≠ 0 ∧ M₀ ≠ 0 ∧ (M * M.conjTranspose).trace⁻¹ • (M * M.conjTranspose) =
      (M₀ * M₀.conjTranspose).trace⁻¹ • (M₀ * M₀.conjTranspose) := by
  obtain ⟨h1, h2, h3⟩ :=
    squareOpenBoundaryState_flux_normalized_density_eq_vacuum_of_isSimplyConnected
      A hA S hBint hBSC g p hp₀ hp₁ hSSC B hvac
  exact ⟨(regionPhysicalCutMatrix_ne_zero_iff _ R).mpr
      ((regionPhysicalCutMatrix_ne_zero_iff _ S).mp h1),
    (regionPhysicalCutMatrix_ne_zero_iff _ R).mpr
      ((regionPhysicalCutMatrix_ne_zero_iff _ S).mp h2),
    regionPhysicalCutMatrix_normalized_reduced_eq_of_subset _ _ hRS h3⟩
end OpenBoundaryMain
end OpenBoundaryDistantVacuumDensity

end TNLean.PEPS
