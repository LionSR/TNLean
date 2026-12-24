/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Injectivity.FluxString.SquareOpenFluxDeformation
public import Mathlib.Algebra.Group.ConjFinite
public import TNLean.PEPS.Injectivity.Regular.RegularSiteGram
public import TNLean.PEPS.Tensor.GraphState.RegularTwistedRegion
import TNLean.PEPS.Injectivity.Flux.RegularCycleFluxMeasurement
import TNLean.PEPS.Injectivity.FluxString.RegularFluxTwistDensity
import TNLean.PEPS.Injectivity.Charge.RegularTwistedStateNonzero
import TNLean.PEPS.Graph.Holonomy.RegularBoundaryRoute

/-!
# Open-square graph flux detection, endpoint immobility, and vacuum reduced densities

This module connects native open-square dual flux paths on the finite open
`(W + 1) × (H + 1)` square lattice `ManyBody.squareLatticeGraph (W + 1) (H + 1)`
to the regular `G`-isometric PEPS formalism (with no periodic wraparound and no
period-at-least-three hypothesis — valid for all `W, H ≥ 1`, i.e., every open
square lattice of size at least `2 × 2`):

1. **Ordered-edge bridge and deformation invariance:** `squareGraphEdgeLabels`
   carries native horizontal and downward vertical labels onto
   `ManyBody.Edge (squareLatticeGraph (W + 1) (H + 1))`, intertwining
   `squareBondGauge` with `regularVertexGaugeOperators`. Any two same-endpoint
   open-square dual paths yield the exact same closed contraction of the
   open-square graph PEPS, even when boundary site tensors are not `G`-invariant
   (`sameState_squareDualFlux`).
2. **Four-spin endpoint detection and immobility:** the four corners of every
   interior plaquette `q : SquarePlaquette W H` form a connected four-site region
   whose counterclockwise boundary walk has holonomy `(squareBondPlaquetteHolonomy p q)⁻¹`.
   A single complete four-spin projective measurement detects the clockwise endpoint
   classes `C[g]` and `C[g⁻¹]` (`exists_squareDualFlux_clockwise_cutMeasurement`),
   and moving an endpoint strictly changes both the four-spin normalized reduced
   density and the physical ray (`squareDualFlux_endpoint_immobile`).
3. **Open-boundary vacuum reduced densities and annular obstruction:** central
   avoiding strings (`squareCentralFlux_normalized_density_eq_vacuum`) and
   noncentral strings avoiding a region's incident edges with an untwisted
   complementary boundary component (`squareAvoidingFlux_normalized_density_eq_vacuum`)
   yield the vacuum normalized reduced density, while an explicit twelve-site
   annular ring on the open `7 × 7` square lattice separates an endpoint-avoiding
   open flux string from vacuum (`squareAnnularFlux_normalized_density_ne_vacuum`).

Source: Schuch, Cirac, and Pérez-García (SCP10), arXiv:1001.3807v3, Definition 6.13,
Lemma 6.14, and Theorem 6.15, local source lines 2166–2267.

**Scope note (closed-graph lemmas vs. open-boundary extensions):**
`squareCentralFlux_normalized_density_eq_vacuum` and
`squareAvoidingFlux_normalized_density_eq_vacuum` in this module act on the closed
simple open-square graph with an already-avoiding dual path. Geometric
avoiding-detour existence and uncrossed complement connectivity are proved in
`TNLean.PEPS.Graph.DualHomotopy.SquareDualHomotopyAvoidance`, and the unconditional
closed-graph theorem (`squareFlux_normalized_density_eq_vacuum_of_isSimplyConnected`),
exact open-boundary vacuum nonvanishing (`squareOpenBoundaryState_vacuum_ne_zero_iff`),
and arbitrary-perimeter-boundary reduced-density equality and boundary independence
are proved in `TNLean.PEPS.Injectivity.FluxString.SquareOpenBoundaryDensity`.
See `docs/paper-gaps/scp10_dual_flux_string_deformation.tex`.
-/

@[expose] public section

noncomputable section
open scoped BigOperators Matrix ComplexOrder
open ManyBody (Edge SquareLatticeVertex squareLatticeGraph squareLatticeRightEdge
  squareLatticeUpEdge squareLatticeGraph_adj_right squareLatticeGraph_adj_up
  IsHorizontalSquareLatticeEdge IsVerticalSquareLatticeEdge
  horizontalSquareLatticeEdge_coords verticalSquareLatticeEdge_coords
  squareLatticeEdge_horizontal_or_vertical squareLatticeEdge_not_horizontal_and_vertical
  IsRegionIncidentEdge IsRegionBoundaryEdge)

namespace TNLean.PEPS

section GraphLabelsAndDeformation

variable {W H : ℕ} {G : Type*} [Group G]

/-- Ordered-edge group labels on `squareLatticeGraph (W + 1) (H + 1)` induced by
native open-square bond labels: rightward horizontal labels stay positive and
upward vertical labels take the inverse of downward native vertical labels.
Source: SCP10, Definition 6.13, lines 2181–2197. -/
def squareGraphEdgeLabels (p : SquareBondLabels W H G)
    (e : Edge (squareLatticeGraph (W + 1) (H + 1))) : G := by
  classical
  exact if h : IsHorizontalSquareLatticeEdge e then
    p.1 (⟨e.val.1.1.val, by
      have hc := horizontalSquareLatticeEdge_coords e h
      have h2 := e.val.2.1.isLt
      omega⟩, e.val.1.2)
  else
    (p.2 (e.val.1.1, ⟨e.val.1.2.val, by
      have hv : IsVerticalSquareLatticeEdge e :=
        (squareLatticeEdge_horizontal_or_vertical e).resolve_left h
      have hc := verticalSquareLatticeEdge_coords e hv
      have h2 := e.val.2.2.isLt
      omega⟩))⁻¹

@[simp]
theorem squareGraphEdgeLabels_rightEdge (p : SquareBondLabels W H G)
    (x : Fin W) (y : Fin (H + 1)) :
    squareGraphEdgeLabels p
      (squareLatticeRightEdge x.val y.val (by omega) y.isLt) = p.1 (x, y) := by
  classical
  have hh : IsHorizontalSquareLatticeEdge
      (squareLatticeRightEdge (width := W + 1) (height := H + 1) x.val y.val (by omega) y.isLt) :=
    ManyBody.squareLatticeRightEdge_isHorizontal (by omega) y.isLt
  rw [squareGraphEdgeLabels, dite_eq_left hh]
  rfl

@[simp]
theorem squareGraphEdgeLabels_upEdge (p : SquareBondLabels W H G)
    (x : Fin (W + 1)) (y : Fin H) :
    squareGraphEdgeLabels p
      (squareLatticeUpEdge x.val y.val x.isLt (by omega)) = (p.2 (x, y))⁻¹ := by
  classical
  have hv : IsVerticalSquareLatticeEdge
      (squareLatticeUpEdge (width := W + 1) (height := H + 1) x.val y.val x.isLt (by omega)) :=
    ManyBody.squareLatticeUpEdge_isVertical x.isLt (by omega)
  have hnh : ¬ IsHorizontalSquareLatticeEdge
      (squareLatticeUpEdge (width := W + 1) (height := H + 1) x.val y.val x.isLt (by omega)) :=
    fun hh => squareLatticeEdge_not_horizontal_and_vertical _ ⟨hh, hv⟩
  rw [squareGraphEdgeLabels, dite_eq_right hnh]
  rfl

@[simp]
theorem squareGraphEdgeLabels_one :
    squareGraphEdgeLabels (W := W) (H := H) (G := G) (1 : SquareBondLabels W H G) = 1 := by
  classical
  funext e
  by_cases hh : IsHorizontalSquareLatticeEdge e
  · simp [squareGraphEdgeLabels, hh]
  · simp [squareGraphEdgeLabels, hh]

/-- Native vertex gauge on open-square bond labels corresponds to
`regularVertexGaugeOperators k⁻¹` on the ordered simple-graph edges.
Source: SCP10, Lemma 6.14, lines 2199–2214. -/
theorem squareGraphEdgeLabels_squareBondGauge
    (k : SquareLatticeVertex (W + 1) (H + 1) → G) (p : SquareBondLabels W H G) :
    squareGraphEdgeLabels (squareBondGauge k p) =
      regularVertexGaugeOperators (fun v => (k v)⁻¹) (squareGraphEdgeLabels p) := by
  classical
  funext e
  rcases e with ⟨⟨⟨x₁, y₁⟩, ⟨x₂, y₂⟩⟩, hlt, hadj⟩
  let e : Edge (squareLatticeGraph (W + 1) (H + 1)) := ⟨((x₁, y₁), (x₂, y₂)), hlt, hadj⟩
  change squareGraphEdgeLabels (squareBondGauge k p) e =
    regularVertexGaugeOperators (fun v => (k v)⁻¹) (squareGraphEdgeLabels p) e
  by_cases hh : IsHorizontalSquareLatticeEdge e
  · have hc := horizontalSquareLatticeEdge_coords e hh
    have hltW : x₁.val < W := by have := x₂.isLt; dsimp only [e] at hc; omega
    have hv1 : (⟨x₁.val, hltW⟩ : Fin W).castSucc = x₁ := Fin.ext rfl
    have hv2 : (⟨x₁.val, hltW⟩ : Fin W).succ = x₂ := Fin.ext hc.2
    have hy : y₁ = y₂ := hc.1
    subst hy
    rw [squareGraphEdgeLabels, dite_eq_left hh, regularVertexGaugeOperators, squareGraphEdgeLabels,
      dite_eq_left hh]
    simp only [e, squareBondGauge, inv_inv, hv1, hv2]
  · have hv : IsVerticalSquareLatticeEdge e :=
      (squareLatticeEdge_horizontal_or_vertical e).resolve_left hh
    have hc := verticalSquareLatticeEdge_coords e hv
    have hltH : y₁.val < H := by have := y₂.isLt; dsimp only [e] at hc; omega
    have hw1 : (⟨y₁.val, hltH⟩ : Fin H).castSucc = y₁ := Fin.ext rfl
    have hw2 : (⟨y₁.val, hltH⟩ : Fin H).succ = y₂ := Fin.ext hc.2
    have hx : x₁ = x₂ := hc.1
    subst hx
    rw [squareGraphEdgeLabels, dite_eq_right hh, regularVertexGaugeOperators, squareGraphEdgeLabels,
      dite_eq_right hh]
    simp only [e, squareBondGauge, mul_inv_rev, inv_inv, hw1, hw2, mul_assoc]

/-- Local regular invariance on a vertex subset `S` makes vertex gauges supported
in `S` preserve the closed graph-PEPS physical vector, leaving site tensors
outside `S` completely arbitrary. Source: SCP10, Lemma 6.14. -/
theorem sameState_regularVertexGauge_of_invariant_on
    {V : Type*} [Fintype V] [LinearOrder V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj]
    {d : ℕ} [Fintype G]
    (a : (v : V) → (IncidentEdge Γ v → G) → Fin d → ℂ)
    (S : Set V) (k : V → G) (hk : ∀ v, v ∉ S → k v = 1)
    (ha : ∀ v ∈ S, ∀ g η s, a v (fun e => g * η e) s = a v η s)
    (u : Edge Γ → G) :
    SameState (groupBondTensor (regularTwistedSite a u))
      (groupBondTensor (regularTwistedSite a (regularVertexGaugeOperators k u))) := by
  classical
  intro σ
  let E : (Edge Γ → G) ≃ VirtualConfig (groupBondTensor a) :=
    Equiv.piCongrRight fun _ => Fintype.equivFin G
  let F : (Edge Γ → G) ≃ (Edge Γ → G) :=
    Equiv.piCongrRight fun e => Equiv.mulLeft (k e.val.1)⁻¹
  unfold stateCoeff
  rw [← Equiv.sum_comp E, ← Equiv.sum_comp E]
  simp only [groupBondTensor, E, Equiv.piCongrRight_apply, Pi.map_apply,
    Equiv.symm_apply_apply]
  conv_rhs => rw [← Equiv.sum_comp F]
  apply Finset.sum_congr rfl
  intro η _
  apply Finset.prod_congr rfl
  intro v _
  have hlabels : regularTwistedLabels (regularVertexGaugeOperators k u) v
      (fun e => F η e.val) = fun e => (k v)⁻¹ * regularTwistedLabels u v
        (fun e => η e.val) e := by
    funext e
    simp only [regularTwistedLabels, F, Equiv.piCongrRight_apply, Pi.map_apply,
      regularVertexGaugeOperators]
    by_cases hh : v = e.val.val.2
    · simp [hh, mul_assoc]
    · have ht : e.val.val.1 = v := e.property.resolve_right (Ne.symm hh)
      simp [hh, ht]
  simp only [regularTwistedSite, hlabels]
  by_cases hv : v ∈ S
  · exact (ha v hv (k v)⁻¹ _ _).symm
  · simp [hk v hv]

/-- **Open-square graph-PEPS deformation invariance:** on `squareLatticeGraph (W + 1) (H + 1)`,
any two same-endpoint open-square dual flux paths produce the exact same physical
PEPS state whenever strictly interior site tensors are locally `G`-invariant;
boundary site tensors are completely arbitrary. Source: SCP10, Lemma 6.14. -/
theorem sameState_squareDualFlux [Fintype G] {d : ℕ}
    (a : (v : SquareLatticeVertex (W + 1) (H + 1)) →
      (IncidentEdge (squareLatticeGraph (W + 1) (H + 1)) v → G) → Fin d → ℂ)
    (ha : ∀ v ∈ squareInteriorVertices W H, ∀ g η s, a v (fun e => g * η e) s = a v η s)
    (g : G) {p₀ p₁ : SquarePlaquette W H} (p q : SquareDualPath p₀ p₁) :
    SameState
      (groupBondTensor (regularTwistedSite a
        (squareGraphEdgeLabels (squareDualFluxLabels g p))))
      (groupBondTensor (regularTwistedSite a
        (squareGraphEdgeLabels (squareDualFluxLabels g q)))) := by
  obtain ⟨k, hk, heq⟩ := squareDualPath_exists_interiorFluxGauge p q g
  rw [heq, squareGraphEdgeLabels_squareBondGauge]
  exact sameState_regularVertexGauge_of_invariant_on a (squareInteriorVertices W H)
    (fun v => (k v)⁻¹) (fun v hv => by simp [hk v hv]) ha _

end GraphLabelsAndDeformation

section PlaquetteDetectionAndImmobility

variable {W H : ℕ} {G : Type*} [Group G]

/-- Counterclockwise four-step boundary walk around an interior plaquette
`q : SquarePlaquette W H` of `squareLatticeGraph (W + 1) (H + 1)`.
Source: SCP10, Theorem 6.15, lines 2217–2267. -/
def squarePlaquetteWalk (q : SquarePlaquette W H) :
    (squareLatticeGraph (W + 1) (H + 1)).Walk
      (q.1.castSucc, q.2.castSucc) (q.1.castSucc, q.2.castSucc) :=
  .cons (squareLatticeGraph_adj_right q.1.castSucc q.2.castSucc (by simp))
    (.cons (squareLatticeGraph_adj_up q.1.succ q.2.castSucc (by simp))
      (.cons (squareLatticeGraph_adj_right q.1.castSucc q.2.succ (by simp)).symm
        (.cons (squareLatticeGraph_adj_up q.1.castSucc q.2.castSucc (by simp)).symm .nil)))

/-- The four physical corner sites of an interior plaquette on the open
`(W + 1) × (H + 1)` square lattice. -/
def squarePlaquetteRegion (q : SquarePlaquette W H) :
    Finset (SquareLatticeVertex (W + 1) (H + 1)) :=
  (squarePlaquetteWalk q).support.toFinset

/-- Every interior plaquette on the open square lattice has exactly four
physical corner sites. -/
theorem squarePlaquetteRegion_card (q : SquarePlaquette W H) :
    (squarePlaquetteRegion q).card = 4 := by
  have hx : q.1.succ ≠ q.1.castSucc := by simp [Fin.ext_iff]
  have hy : q.2.succ ≠ q.2.castSucc := by simp [Fin.ext_iff]
  simp [squarePlaquetteRegion, squarePlaquetteWalk, SimpleGraph.Walk.support,
    Prod.mk.injEq, hx, hy, Ne.symm hx, Ne.symm hy, Fin.ext_iff]

theorem mem_squarePlaquetteRegion_self (q : SquarePlaquette W H) :
    (q.1.castSucc, q.2.castSucc) ∈ squarePlaquetteRegion q :=
  List.mem_toFinset.mpr (squarePlaquetteWalk q).start_mem_support

theorem connected_squarePlaquetteRegion (q : SquarePlaquette W H) :
    ((squareLatticeGraph (W + 1) (H + 1)).induce
      (squarePlaquetteRegion q : Set (SquareLatticeVertex (W + 1) (H + 1)))).Connected := by
  have hR : (squarePlaquetteRegion q : Set (SquareLatticeVertex (W + 1) (H + 1))) =
      {x | x ∈ (squarePlaquetteWalk q).support} := by
    ext x
    simp [squarePlaquetteRegion]
  rw [hR]
  exact (squarePlaquetteWalk q).connected_induce_support

/-- The plaquette loop viewed inside the four-site induced subgraph. -/
def squarePlaquetteInducedWalk (q : SquarePlaquette W H) :
    ((squareLatticeGraph (W + 1) (H + 1)).induce
      (squarePlaquetteRegion q : Set (SquareLatticeVertex (W + 1) (H + 1)))).Walk
      ⟨(q.1.castSucc, q.2.castSucc), mem_squarePlaquetteRegion_self q⟩
      ⟨(q.1.castSucc, q.2.castSucc), mem_squarePlaquetteRegion_self q⟩ :=
  (squarePlaquetteWalk q).induce
    (squarePlaquetteRegion q : Set (SquareLatticeVertex (W + 1) (H + 1)))
    fun _ hx => List.mem_toFinset.mpr hx

private theorem square_directed_right (p : SquareBondLabels W H G)
    (x : Fin W) (y : Fin (H + 1))
    (h : (squareLatticeGraph (W + 1) (H + 1)).Adj (x.castSucc, y) (x.succ, y)) :
    regularDirectedTransport (squareGraphEdgeLabels p) h = p.1 (x, y) := by
  have hlt := (squareLatticeRightEdge (width := W + 1) (height := H + 1) x.val y.val
    (by omega) y.isLt).property.1
  rw [regularDirectedTransport_of_lt _ h hlt]
  exact squareGraphEdgeLabels_rightEdge p x y

private theorem square_directed_up (p : SquareBondLabels W H G)
    (x : Fin (W + 1)) (y : Fin H)
    (h : (squareLatticeGraph (W + 1) (H + 1)).Adj (x, y.castSucc) (x, y.succ)) :
    regularDirectedTransport (squareGraphEdgeLabels p) h = (p.2 (x, y))⁻¹ := by
  have hlt := (squareLatticeUpEdge (width := W + 1) (height := H + 1) x.val y.val
    x.isLt (by omega)).property.1
  rw [regularDirectedTransport_of_lt _ h hlt]
  exact squareGraphEdgeLabels_upEdge p x y

private theorem square_directed_left (p : SquareBondLabels W H G)
    (x : Fin W) (y : Fin (H + 1))
    (h : (squareLatticeGraph (W + 1) (H + 1)).Adj (x.succ, y) (x.castSucc, y)) :
    regularDirectedTransport (squareGraphEdgeLabels p) h = (p.1 (x, y))⁻¹ := by
  simpa only [square_directed_right p x y h.symm] using
    regularDirectedTransport_symm (squareGraphEdgeLabels p) h.symm

private theorem square_directed_down (p : SquareBondLabels W H G)
    (x : Fin (W + 1)) (y : Fin H)
    (h : (squareLatticeGraph (W + 1) (H + 1)).Adj (x, y.succ) (x, y.castSucc)) :
    regularDirectedTransport (squareGraphEdgeLabels p) h = p.2 (x, y) := by
  simpa only [square_directed_up p x y h.symm, inv_inv] using
    regularDirectedTransport_symm (squareGraphEdgeLabels p) h.symm

/-- Counterclockwise plaquette walk holonomy on `squareLatticeGraph (W + 1) (H + 1)`
equals the inverse of the clockwise native plaquette holonomy.
Source: SCP10, Definition 6.13 and Theorem 6.15. -/
theorem regularWalkHolonomy_squarePlaquetteWalk
    (p : SquareBondLabels W H G) (q : SquarePlaquette W H) :
    regularWalkHolonomy (squareGraphEdgeLabels p) (squarePlaquetteWalk q) =
      (squareBondPlaquetteHolonomy p q)⁻¹ := by
  simp only [squarePlaquetteWalk, regularWalkHolonomy_cons, regularWalkHolonomy_nil]
  rw [square_directed_right p q.1 q.2.castSucc, square_directed_up p q.1.succ q.2,
    square_directed_left p q.1 q.2.succ, square_directed_down p q.1.castSucc q.2]
  simp only [squareBondPlaquetteHolonomy, mul_inv_rev, inv_inv, one_mul, mul_assoc]

/-- Clockwise (reverse) plaquette walk holonomy on `squareLatticeGraph (W + 1) (H + 1)`
equals the clockwise native plaquette holonomy. -/
theorem regularWalkHolonomy_squarePlaquetteWalk_reverse
    (p : SquareBondLabels W H G) (q : SquarePlaquette W H) :
    regularWalkHolonomy (squareGraphEdgeLabels p) (squarePlaquetteWalk q).reverse =
      squareBondPlaquetteHolonomy p q := by
  rw [regularWalkHolonomy_reverse, regularWalkHolonomy_squarePlaquetteWalk, inv_inv]

private def squareConjClassesInvEquiv (G : Type*) [Group G] :
    ConjClasses G ≃ ConjClasses G :=
  Quotient.congr (Equiv.inv G) fun a b => by
    change IsConj a b ↔ IsConj a⁻¹ b⁻¹
    rw [isConj_iff, isConj_iff]
    constructor
    · rintro ⟨c, hc⟩
      exact ⟨c, by simpa only [conj_inv] using congrArg Inv.inv hc⟩
    · rintro ⟨c, hc⟩
      exact ⟨c, by simpa only [conj_inv, inv_inv] using congrArg Inv.inv hc⟩

variable [Fintype G] {d : ℕ}

/-- Every open-square dual flux string yields a nonzero physical cut matrix for
regular `G`-isometric sites on `squareLatticeGraph (W + 1) (H + 1)`. -/
theorem squareDualFlux_cutMatrix_ne_zero
    (a : (v : SquareLatticeVertex (W + 1) (H + 1)) →
      (IncidentEdge (squareLatticeGraph (W + 1) (H + 1)) v → G) → Fin d → ℂ)
    (ha : ∀ v, IsGIsometric
      (regularLegRepresentation (IncidentEdge (squareLatticeGraph (W + 1) (H + 1)) v))
      (regularSiteMap (a v)))
    (g : G) {p₀ p₁ : SquarePlaquette W H} (p : SquareDualPath p₀ p₁)
    (R : Finset (SquareLatticeVertex (W + 1) (H + 1))) :
    regularPhysicalCutMatrix
      (regularTwistedSite a (squareGraphEdgeLabels (squareDualFluxLabels g p))) R ≠ 0 := by
  intro hz
  apply stateCoeff_regularTwistedSite_ne_zero_of_isGInjective a
    (fun v => (ha v).toIsGInjective) (squareGraphEdgeLabels (squareDualFluxLabels g p))
  funext σ
  have h := congrFun (congrFun hz (fun v => σ v.val)) (fun v => σ v.val)
  have hres : assembleRegionσ R (fun v => σ v.val) (fun v => σ v.val) = σ :=
    (regionConfigEquiv R).left_inv σ
  simpa only [regularPhysicalCutMatrix, hres, Matrix.zero_apply, Pi.zero_apply] using h

/-- **Four-spin clockwise flux detector on the open square lattice:** one fixed
complete projective measurement on the four corners of any interior plaquette `q`
of `squareLatticeGraph (W + 1) (H + 1)` detects the clockwise conjugacy class
`C[g ^ (δ_{p₀}(q) - δ_{p₁}(q))]` of every open-square dual flux path.
Source: SCP10, Theorem 6.15, lines 2217–2267 (open-boundary square lattice). -/
theorem exists_squareDualFlux_clockwise_cutMeasurement [DecidableEq G]
    (a : (v : SquareLatticeVertex (W + 1) (H + 1)) →
      (IncidentEdge (squareLatticeGraph (W + 1) (H + 1)) v → G) → Fin d → ℂ)
    (ha : ∀ v, IsGIsometric
      (regularLegRepresentation (IncidentEdge (squareLatticeGraph (W + 1) (H + 1)) v))
      (regularSiteMap (a v)))
    (q : SquarePlaquette W H) :
    ∃ Q : Option (ConjClasses G) →
        Matrix (RegionPhysicalConfig (d := d) (squarePlaquetteRegion q))
          (RegionPhysicalConfig (d := d) (squarePlaquetteRegion q)) ℂ,
      (∀ C, (Q C).IsHermitian ∧ (Q C).PosSemidef) ∧
      (∀ C D, Q C * Q D = if C = D then Q C else 0) ∧
      (∑ C, Q C = 1) ∧
      ∀ (g : G) (p₀ p₁ : SquarePlaquette W H) (p : SquareDualPath p₀ p₁)
        (C : Option (ConjClasses G)),
        Q C * regularPhysicalCutMatrix
            (regularTwistedSite a (squareGraphEdgeLabels (squareDualFluxLabels g p)))
            (squarePlaquetteRegion q) =
          if C = some (ConjClasses.mk (g ^ (squarePointMass p₀ q - squarePointMass p₁ q)))
          then regularPhysicalCutMatrix
            (regularTwistedSite a (squareGraphEdgeLabels (squareDualFluxLabels g p)))
            (squarePlaquetteRegion q) else 0 := by
  classical
  obtain ⟨Q, hQh, hQm, hQsum, hQact⟩ := exists_regularClosedWalkClass_physicalMeasurement
    a ha (squarePlaquetteRegion q) (connected_squarePlaquetteRegion q)
    ⟨(q.1.castSucc, q.2.castSucc), mem_squarePlaquetteRegion_self q⟩
    (squarePlaquetteInducedWalk q)
  let E : Option (ConjClasses G) ≃ Option (ConjClasses G) :=
    (squareConjClassesInvEquiv G).optionCongr
  refine ⟨fun C => Q (E C), fun C => hQh (E C), ?_, ?_, ?_⟩
  · intro C D
    simpa only [E.injective.eq_iff] using hQm (E C) (E D)
  · rw [E.sum_comp, hQsum]
  · intro g p₀ p₁ p C
    have hind : regularWalkHolonomy
        (regularRegionInternalOperators (squarePlaquetteRegion q)
          (squareGraphEdgeLabels (squareDualFluxLabels g p)))
        (squarePlaquetteInducedWalk q) =
        (g ^ (squarePointMass p₀ q - squarePointMass p₁ q))⁻¹ := by
      have hwalk : regularWalkHolonomy
          (regularRegionInternalOperators (squarePlaquetteRegion q)
            (squareGraphEdgeLabels (squareDualFluxLabels g p)))
          (squarePlaquetteInducedWalk q) =
          regularWalkHolonomy (squareGraphEdgeLabels (squareDualFluxLabels g p))
            (squarePlaquetteWalk q) := by
        rw [regularWalkHolonomy_inducedWalk]
        exact congrArg _ (SimpleGraph.Walk.map_induce _ _)
      rw [hwalk, regularWalkHolonomy_squarePlaquetteWalk,
        squareBondPlaquetteHolonomy_squareDualFluxLabels]
    have he : E C = some (ConjClasses.mk
        (g ^ (squarePointMass p₀ q - squarePointMass p₁ q))⁻¹) ↔
        C = some (ConjClasses.mk (g ^ (squarePointMass p₀ q - squarePointMass p₁ q))) := by
      change E C = E (some (ConjClasses.mk
        (g ^ (squarePointMass p₀ q - squarePointMass p₁ q)))) ↔ _
      exact E.injective.eq_iff
    have hact := mul_regularPhysicalCutMatrix_eq_ite_of_openRegion_eigen
      (regularTwistedSite a (squareGraphEdgeLabels (squareDualFluxLabels g p)))
      (squarePlaquetteRegion q) (Q (E C))
      (C = some (ConjClasses.mk (g ^ (squarePointMass p₀ q - squarePointMass p₁ q))))
      (fun θ => by
        simpa only [hind, he] using
          hQact (squareGraphEdgeLabels (squareDualFluxLabels g p)) θ (E C))
    exact hact

/-- **Open-square endpoint immobility:** on `squareLatticeGraph (W + 1) (H + 1)`
with regular `G`-isometric sites (`W, H ≥ 1`, any finite group `G`, `g ≠ 1`),
moving an endpoint of an open dual flux string `p : p₀ → p₁` (`p₀ ≠ p₁`) changes
both the four-spin normalized plaquette reduced density at any unshared endpoint
plaquette `q` and the global physical PEPS ray. Source: SCP10, Lemma 6.14 and
Theorem 6.15, lines 2199–2267. -/
theorem squareDualFlux_endpoint_immobile
    (a : (v : SquareLatticeVertex (W + 1) (H + 1)) →
      (IncidentEdge (squareLatticeGraph (W + 1) (H + 1)) v → G) → Fin d → ℂ)
    (ha : ∀ v, IsGIsometric
      (regularLegRepresentation (IncidentEdge (squareLatticeGraph (W + 1) (H + 1)) v))
      (regularSiteMap (a v)))
    {g g' : G} (hg : g ≠ 1) {p₀ p₁ p₀' p₁' : SquarePlaquette W H} (hne : p₀ ≠ p₁)
    (p : SquareDualPath p₀ p₁) (p' : SquareDualPath p₀' p₁') (q : SquarePlaquette W H)
    (hq : (q = p₀ ∨ q = p₁) ∧ (p₀' = p₁' ∨ (q ≠ p₀' ∧ q ≠ p₁'))) :
    let M := regularPhysicalCutMatrix
      (regularTwistedSite a (squareGraphEdgeLabels (squareDualFluxLabels g p)))
      (squarePlaquetteRegion q)
    let N := regularPhysicalCutMatrix
      (regularTwistedSite a (squareGraphEdgeLabels (squareDualFluxLabels g' p')))
      (squarePlaquetteRegion q)
    (M * M.conjTranspose).trace⁻¹ • (M * M.conjTranspose) ≠
      (N * N.conjTranspose).trace⁻¹ • (N * N.conjTranspose) ∧
    ∀ c : ℂ,
      stateCoeff (groupBondTensor (regularTwistedSite a
          (squareGraphEdgeLabels (squareDualFluxLabels g p)))) ≠
        c • stateCoeff (groupBondTensor (regularTwistedSite a
          (squareGraphEdgeLabels (squareDualFluxLabels g' p')))) := by
  classical
  obtain ⟨Q, _, _, _, hQ⟩ := exists_squareDualFlux_clockwise_cutMeasurement a ha q
  let C := some (ConjClasses.mk (g ^ (squarePointMass p₀ q - squarePointMass p₁ q)))
  have hM := squareDualFlux_cutMatrix_ne_zero a ha g p (squarePlaquetteRegion q)
  have hQM : Q C * regularPhysicalCutMatrix
      (regularTwistedSite a (squareGraphEdgeLabels (squareDualFluxLabels g p)))
      (squarePlaquetteRegion q) =
      regularPhysicalCutMatrix
        (regularTwistedSite a (squareGraphEdgeLabels (squareDualFluxLabels g p)))
        (squarePlaquetteRegion q) := by
    simpa only [C, ite_true] using hQ g p₀ p₁ p C
  have hpq : g ^ (squarePointMass p₀ q - squarePointMass p₁ q) ≠ 1 := by
    rcases hq.1 with rfl | rfl
    · simpa [squarePointMass, hne] using hg
    · simpa [squarePointMass, hne.symm] using inv_ne_one.mpr hg
  have hp'q : g' ^ (squarePointMass p₀' q - squarePointMass p₁' q) = 1 := by
    rcases hq.2 with rfl | ⟨h1, h2⟩
    · simp
    · simp [squarePointMass, h1, h2]
  have hc : ConjClasses.mk (g ^ (squarePointMass p₀ q - squarePointMass p₁ q)) ≠
      ConjClasses.mk (g' ^ (squarePointMass p₀' q - squarePointMass p₁' q)) := by
    rw [hp'q, ne_eq, ConjClasses.mk_eq_mk_iff_isConj, isConj_one_left]
    exact hpq
  have hQN : Q C * regularPhysicalCutMatrix
      (regularTwistedSite a (squareGraphEdgeLabels (squareDualFluxLabels g' p')))
      (squarePlaquetteRegion q) = 0 := by
    simpa only [C, Option.some.injEq, ite_eq_right hc] using hQ g' p₀' p₁' p' C
  refine ⟨?_, ?_⟩
  · intro he
    have ht : (regularPhysicalCutMatrix
        (regularTwistedSite a (squareGraphEdgeLabels (squareDualFluxLabels g p)))
        (squarePlaquetteRegion q) *
        (regularPhysicalCutMatrix
          (regularTwistedSite a (squareGraphEdgeLabels (squareDualFluxLabels g p)))
          (squarePlaquetteRegion q)).conjTranspose).trace ≠ 0 :=
      mt Matrix.trace_mul_conjTranspose_self_eq_zero_iff.mp hM
    have hmul := congrArg (fun K => Q C * K) he
    rw [Matrix.mul_smul, Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      hQM, hQN, Matrix.zero_mul, smul_zero] at hmul
    exact hM (Matrix.self_mul_conjTranspose_eq_zero.mp
      ((smul_eq_zero.mp hmul).resolve_left (inv_ne_zero ht)))
  · intro c hstate
    have hcut : regularPhysicalCutMatrix
        (regularTwistedSite a (squareGraphEdgeLabels (squareDualFluxLabels g p)))
        (squarePlaquetteRegion q) =
        c • regularPhysicalCutMatrix
          (regularTwistedSite a (squareGraphEdgeLabels (squareDualFluxLabels g' p')))
          (squarePlaquetteRegion q) := by
      ext σ τ
      have hval := congrFun hstate (assembleRegionσ (squarePlaquetteRegion q) σ τ)
      simpa only [regularPhysicalCutMatrix, Matrix.smul_apply, Pi.smul_apply,
        smul_eq_mul] using hval
    have hmul := congrArg (fun K => Q C * K) hcut
    rw [hQM, Matrix.mul_smul, hQN, smul_zero] at hmul
    exact hM hmul

end PlaquetteDetectionAndImmobility

section VacuumDensityAndAnnularObstruction

variable {W H : ℕ} {G : Type*} [Group G] [Fintype G] {d : ℕ}

/-- **Central open-square vacuum reduced density:** if `g` is central in `G` and
an open-square dual flux string `p` avoids every edge incident to `R`, the
observed reduced density on `R` equals the vacuum one (no connectedness or
boundary-topology hypothesis on `R` is needed). Source: SCP10, Lemma 6.14. -/
theorem squareCentralFlux_normalized_density_eq_vacuum
    (a : (v : SquareLatticeVertex (W + 1) (H + 1)) →
      (IncidentEdge (squareLatticeGraph (W + 1) (H + 1)) v → G) → Fin d → ℂ)
    (ha : ∀ v, IsGIsometric
      (regularLegRepresentation (IncidentEdge (squareLatticeGraph (W + 1) (H + 1)) v))
      (regularSiteMap (a v)))
    (g : G) (hg : ∀ x : G, Commute g x) {p₀ p₁ : SquarePlaquette W H}
    (p : SquareDualPath p₀ p₁) (R : Finset (SquareLatticeVertex (W + 1) (H + 1)))
    (hR : ∀ e : Edge (squareLatticeGraph (W + 1) (H + 1)),
      IsRegionIncidentEdge R e → squareGraphEdgeLabels (squareDualFluxLabels g p) e = 1) :
    let M := regularPhysicalCutMatrix
      (regularTwistedSite a (squareGraphEdgeLabels (squareDualFluxLabels g p))) R
    let M₀ := regularPhysicalCutMatrix a R
    (M * M.conjTranspose).trace⁻¹ • (M * M.conjTranspose) =
      (M₀ * M₀.conjTranspose).trace⁻¹ • (M₀ * M₀.conjTranspose) := by
  classical
  have hcomm : ∀ (e : Edge (squareLatticeGraph (W + 1) (H + 1))) (x : G),
      Commute (squareGraphEdgeLabels (squareDualFluxLabels g p) e) x := by
    intro e x
    by_cases hh : IsHorizontalSquareLatticeEdge e
    · simp only [squareGraphEdgeLabels, hh, ↓reduceDIte, squareDualFluxLabels,
        squareFluxPowerLabels]
      exact (hg x).zpow_left _
    · simp only [squareGraphEdgeLabels, hh, ↓reduceDIte, squareDualFluxLabels,
        squareFluxPowerLabels]
      exact ((hg x).zpow_left _).inv_left
  exact regularPhysicalCutMatrix_normalized_reduced_eq_of_central a ha
    (squareGraphEdgeLabels (squareDualFluxLabels g p)) hcomm R hR

/-- **Noncentral open-square vacuum reduced density:** if an open-square dual
flux string `p` avoids every edge incident to a connected region `R` and the
complementary boundary endpoints of `R` lie in one untwisted component of `Rᶜ`,
both cuts are nonzero and the normalized reduced density on `R` (and hence on
every subregion `R' ⊆ R`) equals the vacuum one. Source: SCP10, Lemma 6.14. -/
theorem squareAvoidingFlux_normalized_density_eq_vacuum
    (a : (v : SquareLatticeVertex (W + 1) (H + 1)) →
      (IncidentEdge (squareLatticeGraph (W + 1) (H + 1)) v → G) → Fin d → ℂ)
    (ha : ∀ v, IsGIsometric
      (regularLegRepresentation (IncidentEdge (squareLatticeGraph (W + 1) (H + 1)) v))
      (regularSiteMap (a v)))
    (g : G) {p₀ p₁ : SquarePlaquette W H} (p : SquareDualPath p₀ p₁)
    (R : Finset (SquareLatticeVertex (W + 1) (H + 1)))
    (hR : ((squareLatticeGraph (W + 1) (H + 1)).induce
      (R : Set (SquareLatticeVertex (W + 1) (H + 1)))).Connected)
    (hS : ((squareLatticeGraph (W + 1) (H + 1)).induce
      ((Finset.univ \ R : Finset (SquareLatticeVertex (W + 1) (H + 1))) :
        Set (SquareLatticeVertex (W + 1) (H + 1)))).Connected)
    (hB : Nonempty {e : Edge (squareLatticeGraph (W + 1) (H + 1)) // IsRegionBoundaryEdge R e})
    (U : SimpleGraph {v : SquareLatticeVertex (W + 1) (H + 1) // v ∈ Finset.univ \ R})
    (hU : U ≤ (squareLatticeGraph (W + 1) (H + 1)).induce
      ((Finset.univ \ R : Finset (SquareLatticeVertex (W + 1) (H + 1))) :
        Set (SquareLatticeVertex (W + 1) (H + 1))))
    (o : {v : SquareLatticeVertex (W + 1) (H + 1) // v ∈ Finset.univ \ R})
    (hu : ∀ {v w : {v : SquareLatticeVertex (W + 1) (H + 1) // v ∈ Finset.univ \ R}}
      (h : U.Adj v w),
      regularDirectedTransport (squareGraphEdgeLabels (squareDualFluxLabels g p)) (hU h) = 1)
    (hboundary : ∀ v : {v : SquareLatticeVertex (W + 1) (H + 1) // v ∈ Finset.univ \ R},
      (∃ w ∈ R, (squareLatticeGraph (W + 1) (H + 1)).Adj v.val w) → U.Reachable o v)
    (hincident : ∀ e : Edge (squareLatticeGraph (W + 1) (H + 1)),
      IsRegionIncidentEdge R e → squareGraphEdgeLabels (squareDualFluxLabels g p) e = 1) :
    let M := regularPhysicalCutMatrix
      (regularTwistedSite a (squareGraphEdgeLabels (squareDualFluxLabels g p))) R
    let M₀ := regularPhysicalCutMatrix a R
    M ≠ 0 ∧ M₀ ≠ 0 ∧
      (M * M.conjTranspose).trace⁻¹ • (M * M.conjTranspose) =
        (M₀ * M₀.conjTranspose).trace⁻¹ • (M₀ * M₀.conjTranspose) :=
  regularPhysicalCutMatrix_normalized_reduced_eq_of_untwisted_boundary_component
    a ha R hR hS hB U hU o (squareGraphEdgeLabels (squareDualFluxLabels g p))
    hu hboundary hincident

section OpenAnnularObstruction

/-- The square lattice with seven vertices on each side. -/
abbrev Sq7 := squareLatticeGraph 7 7
local instance : Quiver (SquarePlaquette 6 6) := squareDualQuiver 6 6

/-- Twelve-edge counterclockwise perimeter of `[0, 3] × [0, 3]` on the open
`7 × 7` square lattice `squareLatticeGraph 7 7`. -/
def squareAnnularObservationWalk : Sq7.Walk ((0 : Fin 7), (0 : Fin 7)) (0, 0) :=
  .cons (squareLatticeGraph_adj_right 0 0 (by decide))
    (.cons (squareLatticeGraph_adj_right 1 0 (by decide))
      (.cons (squareLatticeGraph_adj_right 2 0 (by decide))
        (.cons (squareLatticeGraph_adj_up 3 0 (by decide))
          (.cons (squareLatticeGraph_adj_up 3 1 (by decide))
            (.cons (squareLatticeGraph_adj_up 3 2 (by decide))
              (.cons (squareLatticeGraph_adj_right 2 3 (by decide)).symm
                (.cons (squareLatticeGraph_adj_right 1 3 (by decide)).symm
                  (.cons (squareLatticeGraph_adj_right 0 3 (by decide)).symm
                    (.cons (squareLatticeGraph_adj_up 0 2 (by decide)).symm
                      (.cons (squareLatticeGraph_adj_up 0 1 (by decide)).symm
                        (.cons (squareLatticeGraph_adj_up 0 0 (by decide)).symm .nil)))))))))))

/-- The twelve observed perimeter sites on the open `7 × 7` square lattice. -/
def squareAnnularObservationRegion : Finset (SquareLatticeVertex 7 7) :=
  squareAnnularObservationWalk.support.toFinset

/-- Four-step eastward dual flux string from plaquette `(1, 1)` (inside the
unobserved hole) to plaquette `(5, 1)` (outside the perimeter) on the open
`7 × 7` square lattice. -/
def squareAnnularFluxPath :
    SquareDualPath (W := 6) (H := 6) ((1 : Fin 6), (1 : Fin 6)) (5, 1) :=
  (((Quiver.Path.nil.cons (SquareDualStep.east 1 (by decide) 1)).cons
    (SquareDualStep.east 2 (by decide) 1)).cons
      (SquareDualStep.east 3 (by decide) 1)).cons (SquareDualStep.east 4 (by decide) 1)

/-- All eight physical corners of the two endpoint plaquettes `(1, 1)` and `(5, 1)`
lie strictly outside the observed twelve-site perimeter. -/
theorem squareAnnularFluxPath_endpoint_corners_outside :
    ∀ a ∈ ({((1 : Fin 6), (1 : Fin 6)), (5, 1)} : Finset (SquarePlaquette 6 6)),
      (a.1.castSucc, a.2.castSucc) ∉ squareAnnularObservationRegion ∧
      (a.1.succ, a.2.castSucc) ∉ squareAnnularObservationRegion ∧
      (a.1.castSucc, a.2.succ) ∉ squareAnnularObservationRegion ∧
      (a.1.succ, a.2.succ) ∉ squareAnnularObservationRegion := by
  decide

private theorem squareAnnular_connected :
    (Sq7.induce (squareAnnularObservationRegion : Set (SquareLatticeVertex 7 7))).Connected := by
  have hR : (squareAnnularObservationRegion : Set (SquareLatticeVertex 7 7)) =
      {v | v ∈ squareAnnularObservationWalk.support} := by
    ext v
    simp [squareAnnularObservationRegion]
  rw [hR]
  exact squareAnnularObservationWalk.connected_induce_support

private def squareAnnularRoot :
    {v : SquareLatticeVertex 7 7 // v ∈ squareAnnularObservationRegion} :=
  ⟨(0, 0), List.mem_toFinset.mpr squareAnnularObservationWalk.start_mem_support⟩

private def squareAnnularInducedWalk :
    (Sq7.induce (squareAnnularObservationRegion : Set (SquareLatticeVertex 7 7))).Walk
      squareAnnularRoot squareAnnularRoot :=
  squareAnnularObservationWalk.induce
    (squareAnnularObservationRegion : Set (SquareLatticeVertex 7 7))
    fun _ h => List.mem_toFinset.mpr h

omit [Fintype G] in
private theorem squareAnnular_holonomy (g : G) :
    regularWalkHolonomy
      (squareGraphEdgeLabels (squareDualFluxLabels g squareAnnularFluxPath))
      squareAnnularObservationWalk = g⁻¹ := by
  simp only [squareAnnularObservationWalk, regularWalkHolonomy_cons,
    regularWalkHolonomy_nil]
  rw [square_directed_right _ 0 0, square_directed_right _ 1 0, square_directed_right _ 2 0,
    square_directed_up _ 3 0, square_directed_up _ 3 1, square_directed_up _ 3 2,
    square_directed_left _ 2 3, square_directed_left _ 1 3, square_directed_left _ 0 3,
    square_directed_down _ 0 2, square_directed_down _ 0 1, square_directed_down _ 0 0]
  norm_num [squareDualFluxLabels, squareFluxPowerLabels, squareAnnularFluxPath,
    squareDualPathCrossings, SquareDualStep.crossings, squarePointMass]

omit [Fintype G] in
private theorem squareAnnular_vacuum_holonomy :
    regularWalkHolonomy (squareGraphEdgeLabels (1 : SquareBondLabels 6 6 G))
      squareAnnularObservationWalk = 1 := by
  simp only [squareAnnularObservationWalk, regularWalkHolonomy_cons,
    regularWalkHolonomy_nil]
  rw [square_directed_right _ 0 0, square_directed_right _ 1 0, square_directed_right _ 2 0,
    square_directed_up _ 3 0, square_directed_up _ 3 1, square_directed_up _ 3 2,
    square_directed_left _ 2 3, square_directed_left _ 1 3, square_directed_left _ 0 3,
    square_directed_down _ 0 2, square_directed_down _ 0 1, square_directed_down _ 0 0]
  simp

/-- **Open-boundary annular Wilson-loop obstruction:** on the open `7 × 7`
square lattice `squareLatticeGraph 7 7`, the twelve-site perimeter of
`[0, 3] × [0, 3]` excludes every corner of both endpoints of `squareAnnularFluxPath`,
yet for every finite group `G`, every `g ≠ 1`, and every regular `G`-isometric
PEPS tensor family, both cuts are nonzero and the normalized reduced density on
the perimeter strictly differs from vacuum. Source: physical Wilson-loop
obstruction to endpoint-only wording in SCP10, Lemma 6.14 and Theorem 6.15,
on open-boundary square-lattice geometry. -/
theorem squareAnnularFlux_normalized_density_ne_vacuum
    (a : (v : SquareLatticeVertex 7 7) →
      (IncidentEdge Sq7 v → G) → Fin d → ℂ)
    (ha : ∀ v, IsGIsometric
      (regularLegRepresentation (IncidentEdge Sq7 v))
      (regularSiteMap (a v)))
    (g : G) (hg : g ≠ 1) :
    let M := regularPhysicalCutMatrix
      (regularTwistedSite a
        (squareGraphEdgeLabels (squareDualFluxLabels g squareAnnularFluxPath)))
      squareAnnularObservationRegion
    let M₀ := regularPhysicalCutMatrix a squareAnnularObservationRegion
    M ≠ 0 ∧ M₀ ≠ 0 ∧
      (M * M.conjTranspose).trace⁻¹ • (M * M.conjTranspose) ≠
        (M₀ * M₀.conjTranspose).trace⁻¹ • (M₀ * M₀.conjTranspose) := by
  classical
  obtain ⟨Q, _, _, _, hQ⟩ := exists_regularClosedWalkClass_physicalMeasurement
    a ha squareAnnularObservationRegion squareAnnular_connected
    squareAnnularRoot squareAnnularInducedWalk
  have hM := squareDualFlux_cutMatrix_ne_zero a ha g squareAnnularFluxPath
    squareAnnularObservationRegion
  have hM₀ : regularPhysicalCutMatrix a squareAnnularObservationRegion ≠ 0 := by
    have h0 := squareDualFlux_cutMatrix_ne_zero a ha (1 : G) squareAnnularFluxPath
      squareAnnularObservationRegion
    have hone : squareGraphEdgeLabels (squareDualFluxLabels (1 : G) squareAnnularFluxPath) =
        fun _ => 1 := by
      have h1 : squareDualFluxLabels (1 : G) squareAnnularFluxPath = 1 := by
        ext e <;> simp [squareDualFluxLabels, squareFluxPowerLabels]
      rw [h1, squareGraphEdgeLabels_one]
      rfl
    rw [hone, regularTwistedSite_one] at h0
    exact h0
  have hind (u : Edge Sq7 → G) :
      regularWalkHolonomy (regularRegionInternalOperators squareAnnularObservationRegion u)
        squareAnnularInducedWalk = regularWalkHolonomy u squareAnnularObservationWalk := by
    rw [regularWalkHolonomy_inducedWalk]
    exact congrArg _ (SimpleGraph.Walk.map_induce _ _)
  let C := some (ConjClasses.mk g⁻¹)
  have hQM : Q C * regularPhysicalCutMatrix
      (regularTwistedSite a
        (squareGraphEdgeLabels (squareDualFluxLabels g squareAnnularFluxPath)))
      squareAnnularObservationRegion =
      regularPhysicalCutMatrix
        (regularTwistedSite a
          (squareGraphEdgeLabels (squareDualFluxLabels g squareAnnularFluxPath)))
        squareAnnularObservationRegion := by
    have h := mul_regularPhysicalCutMatrix_eq_ite_of_openRegion_eigen
      (regularTwistedSite a
        (squareGraphEdgeLabels (squareDualFluxLabels g squareAnnularFluxPath)))
      squareAnnularObservationRegion (Q C) True (fun θ => by
        have h' := hQ (squareGraphEdgeLabels (squareDualFluxLabels g squareAnnularFluxPath)) θ C
        rw [hind, squareAnnular_holonomy] at h'
        simpa only [C, ite_true] using h')
    simpa only [ite_true] using h
  have hc : ConjClasses.mk g⁻¹ ≠ ConjClasses.mk (1 : G) := by
    rw [ne_eq, ConjClasses.mk_eq_mk_iff_isConj, isConj_one_left]
    exact inv_ne_one.mpr hg
  have hQM₀ : Q C * regularPhysicalCutMatrix a squareAnnularObservationRegion = 0 := by
    have h := mul_regularPhysicalCutMatrix_eq_ite_of_openRegion_eigen
      (regularTwistedSite a (squareGraphEdgeLabels (1 : SquareBondLabels 6 6 G)))
      squareAnnularObservationRegion (Q C) False (fun θ => by
        have h' := hQ (squareGraphEdgeLabels (1 : SquareBondLabels 6 6 G)) θ C
        rw [hind, squareAnnular_vacuum_holonomy] at h'
        simpa only [C, Option.some.injEq, ite_eq_right hc, ite_false] using h')
    have hone : squareGraphEdgeLabels (1 : SquareBondLabels 6 6 G) = fun _ => 1 := by
      rw [squareGraphEdgeLabels_one]
      rfl
    rw [hone, regularTwistedSite_one] at h
    simpa only [ite_false] using h
  refine ⟨hM, hM₀, ?_⟩
  intro he
  have ht : (regularPhysicalCutMatrix
      (regularTwistedSite a
        (squareGraphEdgeLabels (squareDualFluxLabels g squareAnnularFluxPath)))
      squareAnnularObservationRegion *
      (regularPhysicalCutMatrix
        (regularTwistedSite a
          (squareGraphEdgeLabels (squareDualFluxLabels g squareAnnularFluxPath)))
        squareAnnularObservationRegion).conjTranspose).trace ≠ 0 :=
    mt Matrix.trace_mul_conjTranspose_self_eq_zero_iff.mp hM
  have hmul := congrArg (fun K => Q C * K) he
  rw [Matrix.mul_smul, Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    hQM, hQM₀, Matrix.zero_mul, smul_zero] at hmul
  exact hM (Matrix.self_mul_conjTranspose_eq_zero.mp
    ((smul_eq_zero.mp hmul).resolve_left (inv_ne_zero ht)))

end OpenAnnularObstruction

end VacuumDensityAndAnnularObstruction

end TNLean.PEPS
