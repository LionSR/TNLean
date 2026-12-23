/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.PEPS.Graph.Walk.SquareDualHomotopyAvoidance
import TNLean.PEPS.Injectivity.FluxString.SquareOpenFluxDetection
import TNLean.PEPS.Injectivity.Regular.RegularTorusSite
import TNLean.PEPS.Tensor.GraphState.GraphOpenRegionGluing
import TNLean.PEPS.Tensor.GraphState.RegularTwistedRegionGram

/-!
# Open-square arbitrary-perimeter-boundary reduced density for flux strings

Entrywise contraction identity (`squareOpenCoefficient_eq_graphOpenRegionNetwork`), vacuum
nonvanishing (`squareOpenBoundaryState_vacuum_ne_zero_iff`), arbitrary-perimeter reduced density
equality and boundary independence, and the closed-graph avoiding-detour theorem
(`squareFlux_normalized_density_eq_vacuum_of_isSimplyConnected`) on `(W + 1) × (H + 1)`.
Source: SCP10, arXiv:1001.3807v3, Definition 6.13, Lemma 6.14, lines 2166–2214.
-/
noncomputable section
open scoped BigOperators Matrix ComplexOrder
open ManyBody (Edge SquareLatticeVertex squareLatticeGraph squareLatticeRightEdge
  squareLatticeUpEdge IsHorizontalSquareLatticeEdge IsVerticalSquareLatticeEdge
  horizontalSquareLatticeEdge_coords verticalSquareLatticeEdge_coords
  squareLatticeEdge_horizontal_or_vertical IsRegionIncidentEdge IsRegionBoundaryEdge)
open TNLean.PEPS.DependentBondNetwork TNLean.Network.DependentBondNetwork
namespace TNLean.PEPS

/-- Virtual configuration on the dangling perimeter boundary endpoints of the open
`(W + 1) × (H + 1)` square lattice. -/
abbrev SquareOpenBoundaryConfig (W H : ℕ) (G : Type*) :=
  RegionBoundaryEndpoint (squareOpenTail (W := W) (H := H)) squareOpenHead
    (squareOpenSiteSet W H) → G

private abbrev SqVert (W H : ℕ) := SquareLatticeVertex (W + 1) (H + 1)
private abbrev SqTensor (W H d : ℕ) (G : Type*) := SqVert W H → G → G → G → G → Fin d → ℂ
private abbrev OpenSiteCfg (W H : ℕ) (G : Type*) :=
  RegionSiteConfig (squareOpenTail (W := W) (H := H)) squareOpenHead
    (squareOpenSiteSet W H) (V := G)
private abbrev ExtEdge (W H : ℕ) := Edge (squareExtendedGraph W H)
private abbrev IncPhys (W H : ℕ) :=
  {e : ExtEdge W H // IsRegionIncidentEdge (squareExtendedPhysRegion W H) e}
private abbrev BdyExt {W H : ℕ} (S : Finset (SquareExtendedVertex W H)) :=
  {f : ExtEdge W H // IsRegionBoundaryEdge S f}
private abbrev rExt {W H : ℕ} (R : Finset (SqVert W H)) : Finset (SquareExtendedVertex W H) :=
  R.image Sum.inl
private abbrev sExt {W H : ℕ} (R : Finset (SqVert W H)) : Finset (SquareExtendedVertex W H) :=
  (Finset.univ \ R).image Sum.inl
section ExtendedGraphContraction
variable {W H d : ℕ} {G : Type*}
private def perimOpenEndpoint : SquarePerimeterLeg W H → SquareOpenBond W H × Bool
  | .left y => (.leftBdy y, true) | .right y => (.rightBdy y, false)
  | .top x => (.topBdy x, true)   | .bottom x => (.bottomBdy x, false)

open scoped Classical in
/-- Bijection between `SquareOpenBond W H` and edges of `squareExtendedGraph W H`. -/
def squareOpenBondEquiv (W H : ℕ) : SquareOpenBond W H ≃ Edge (squareExtendedGraph W H) where
  toFun
    | .horiz b => squareExtendedInternalEdge
        (squareLatticeRightEdge b.1.val b.2.val (by omega) b.2.isLt)
    | .vert b => squareExtendedInternalEdge
        (squareLatticeUpEdge b.1.val b.2.val b.1.isLt (by omega))
    | .leftBdy y => squareExtendedPerimeterEdge (.left y)
    | .rightBdy y => squareExtendedPerimeterEdge (.right y)
    | .topBdy x => squareExtendedPerimeterEdge (.top x)
    | .bottomBdy x => squareExtendedPerimeterEdge (.bottom x)
  invFun e := match squareExtendedEdgeEquiv W H e with
    | .inl f => if hh : IsHorizontalSquareLatticeEdge f then .horiz (⟨f.val.1.1.val, by
        have := horizontalSquareLatticeEdge_coords f hh; have := f.val.2.1.isLt; omega⟩, f.val.1.2)
      else .vert (f.val.1.1, ⟨f.val.1.2.val, by
        have := verticalSquareLatticeEdge_coords f
          ((squareLatticeEdge_horizontal_or_vertical f).resolve_left hh)
        have := f.val.2.2.isLt; omega⟩)
    | .inr (.left y) => .leftBdy y | .inr (.right y) => .rightBdy y
    | .inr (.top x) => .topBdy x   | .inr (.bottom x) => .bottomBdy x
  left_inv b := by
    cases b with
    | horiz b => simp [squareExtendedEdgeEquiv, squareExtendedInternalEdge,
        ManyBody.squareLatticeRightEdge_isHorizontal (width := W + 1) (height := H + 1)
          (x := b.1.val) (y := b.2.val) (by omega) b.2.isLt]; rfl
    | vert b =>
      have hnh : ¬ IsHorizontalSquareLatticeEdge (squareLatticeUpEdge (width := W + 1)
          (height := H + 1) b.1.val b.2.val b.1.isLt (by omega)) := fun h =>
        ManyBody.squareLatticeEdge_not_horizontal_and_vertical _
          ⟨h, ManyBody.squareLatticeUpEdge_isVertical b.1.isLt (by omega)⟩
      simp [squareExtendedEdgeEquiv, squareExtendedInternalEdge, hnh]; rfl
    | leftBdy _ | rightBdy _ | topBdy _ | bottomBdy _ => rfl
  right_inv e := by
    obtain ⟨f | ℓ, rfl⟩ := (squareExtendedEdgeEquiv W H).symm.surjective e
    · by_cases hh : IsHorizontalSquareLatticeEdge f <;>
        simp only [Equiv.apply_symm_apply, hh, ↓reduceDIte]
      · exact congrArg squareExtendedInternalEdge
          (ManyBody.horizontalSquareLatticeEdge_eq_rightEdge f hh).symm
      · exact congrArg squareExtendedInternalEdge (ManyBody.verticalSquareLatticeEdge_eq_upEdge f
          ((squareLatticeEdge_horizontal_or_vertical f).resolve_left hh)).symm
    · cases ℓ <;> rfl

/-- Boundary endpoints of the open-square multigraph correspond bijectively to perimeter legs. -/
def squareOpenBoundaryEndpointEquiv (W H : ℕ) :
    RegionBoundaryEndpoint (squareOpenTail (W := W) (H := H)) squareOpenHead
      (squareOpenSiteSet W H) ≃ SquarePerimeterLeg W H where
  toFun
    | ⟨(.leftBdy y, true), _⟩ => .left y   | ⟨(.rightBdy y, false), _⟩ => .right y
    | ⟨(.topBdy x, true), _⟩ => .top x     | ⟨(.bottomBdy x, false), _⟩ => .bottom x
    | ⟨(.horiz _, d), _, h⟩ | ⟨(.vert _, d), _, h⟩ =>
      by cases d <;> simp [endpointVertex, squareOpenTail, squareOpenHead, squareOpenSiteSet] at h
    | ⟨(.leftBdy _, false), h, _⟩ | ⟨(.rightBdy _, true), h, _⟩
    | ⟨(.topBdy _, false), h, _⟩ | ⟨(.bottomBdy _, true), h, _⟩ =>
      by simp [endpointVertex, squareOpenTail, squareOpenHead, squareOpenSiteSet] at h
  invFun ℓ := ⟨perimOpenEndpoint ℓ, by cases ℓ <;> simp [perimOpenEndpoint, endpointVertex,
    squareOpenHead, squareOpenTail, squareOpenSiteSet]⟩
  left_inv
    | ⟨(.leftBdy _, true), _⟩ | ⟨(.rightBdy _, false), _⟩
    | ⟨(.topBdy _, true), _⟩ | ⟨(.bottomBdy _, false), _⟩ => rfl
    | ⟨(.horiz _, d), _, h⟩ | ⟨(.vert _, d), _, h⟩ =>
      by cases d <;> simp [endpointVertex, squareOpenTail, squareOpenHead, squareOpenSiteSet] at h
    | ⟨(.leftBdy _, false), h, _⟩ | ⟨(.rightBdy _, true), h, _⟩
    | ⟨(.topBdy _, false), h, _⟩ | ⟨(.bottomBdy _, true), h, _⟩ =>
      by simp [endpointVertex, squareOpenTail, squareOpenHead, squareOpenSiteSet] at h
  right_inv ℓ := by cases ℓ <;> rfl
private theorem squareOpenBondEquiv_mem_inl_iff (b : SquareOpenBond W H) (v : SqVert W H) :
    ((squareOpenBondEquiv W H b).val.1 = .inl v ∨ (squareOpenBondEquiv W H b).val.2 = .inl v) ↔
      squareOpenTail b = some v ∨ squareOpenHead b = some v := by
  cases b with
  | horiz e =>
    change (Sum.inl (⟨e.1.val, _⟩, ⟨e.2.val, _⟩) = Sum.inl v ∨
      Sum.inl (⟨e.1.val + 1, _⟩, ⟨e.2.val, _⟩) = Sum.inl v) ↔ _
    simp [squareOpenTail, squareOpenHead, Prod.ext_iff, Fin.ext_iff]
  | vert e =>
    change (Sum.inl (⟨e.1.val, _⟩, ⟨e.2.val, _⟩) = Sum.inl v ∨
      Sum.inl (⟨e.1.val, _⟩, ⟨e.2.val + 1, _⟩) = Sum.inl v) ↔ _
    simpa [squareOpenTail, squareOpenHead, Prod.ext_iff, Fin.ext_iff] using or_comm
  | leftBdy _ | rightBdy _ | topBdy _ | bottomBdy _ =>
    simp [squareOpenBondEquiv, squareExtendedPerimeterEdge, squarePerimeterSite,
      squareOpenTail, squareOpenHead]

/-- Bijection between incident edges of `.inl v` in `squareExtendedGraph W H` and incident
endpoints of `some v` in `squareOpenTail`/`squareOpenHead`. -/
def squareExtendedToOpenIncidentEquiv (v : SquareLatticeVertex (W + 1) (H + 1)) :
    IncidentEdge (squareExtendedGraph W H) (.inl v) ≃
      IncidentEndpoint (squareOpenTail (W := W) (H := H)) squareOpenHead (some v) where
  toFun f :=
    let b := (squareOpenBondEquiv W H).symm f.val
    have hb := (squareOpenBondEquiv_mem_inl_iff b v).mp
      (by rw [(squareOpenBondEquiv W H).apply_symm_apply]; exact f.property)
    if hh : squareOpenHead b = some v then ⟨(b, true), hh⟩
    else ⟨(b, false), hb.resolve_right hh⟩
  invFun p := ⟨squareOpenBondEquiv W H p.val.1, (squareOpenBondEquiv_mem_inl_iff p.val.1 v).mpr (by
    rcases p with ⟨⟨b, false | true⟩, hp⟩; exacts [Or.inl hp, Or.inr hp])⟩
  left_inv f := Subtype.ext (by
    dsimp only; split_ifs <;> exact (squareOpenBondEquiv W H).apply_symm_apply f.val)
  right_inv p := by
    rcases p with ⟨⟨b, false | true⟩, hp⟩
    · apply Subtype.ext; simp only [Equiv.symm_apply_apply]; change squareOpenTail b = some v at hp
      have hne : squareOpenHead b ≠ some v := fun h => by
        have hth := hp.trans h.symm
        cases b
        · have := congrArg (Option.map (·.1.val)) hth; simp [squareOpenTail, squareOpenHead] at this
        · have := congrArg (Option.map (·.2.val)) hth; simp [squareOpenTail, squareOpenHead] at this
        all_goals simp [squareOpenTail, squareOpenHead] at hth
      simp [hne]
    · exact Subtype.ext (by simp [show squareOpenHead b = some v from hp])
/-- Every physical site of `squareExtendedGraph W H` has four incident edges in
`(top, right, down, left)` order matching `squareIncidentEquiv`. -/
def squareExtendedIncidentEquiv (v : SquareLatticeVertex (W + 1) (H + 1)) :
    IncidentEdge (squareExtendedGraph W H) (.inl v) ≃ Fin 4 :=
  (squareExtendedToOpenIncidentEquiv v).trans (squareIncidentEquiv v)
/-- Lift four-leg tensors `A` to `squareExtendedGraph W H` (zero on dangling perimeter vertices). -/
def squareExtendedSite (A : SquareLatticeVertex (W + 1) (H + 1) → G → G → G → G → Fin d → ℂ) :
    (v : SquareExtendedVertex W H) →
      (IncidentEdge (squareExtendedGraph W H) v → G) → Fin d → ℂ
  | .inl v, η, s =>
    A v (η ((squareExtendedIncidentEquiv v).symm 0)) (η ((squareExtendedIncidentEquiv v).symm 1))
      (η ((squareExtendedIncidentEquiv v).symm 2)) (η ((squareExtendedIncidentEquiv v).symm 3)) s
  | .inr _, _, _ => 0
/-- Lift native bond labels onto `squareExtendedGraph W H`, placing `1` on perimeter edges. -/
def squareExtendedEdgeLabels [Group G] (t : SquareBondLabels W H G)
    (e : Edge (squareExtendedGraph W H)) : G :=
  match squareExtendedEdgeEquiv W H e with | .inl f => squareGraphEdgeLabels t f | .inr _ => 1
@[simp] theorem squareExtendedEdgeLabels_one [Group G] :
    squareExtendedEdgeLabels (W := W) (H := H) (G := G) 1 = fun _ => 1 := by
  funext e; unfold squareExtendedEdgeLabels
  cases squareExtendedEdgeEquiv W H e with | inl _ => simp | inr _ => rfl
@[simp] theorem squareExtendedEdgeLabels_internal [Group G] (t : SquareBondLabels W H G)
    (f : Edge (squareLatticeGraph (W + 1) (H + 1))) :
    squareExtendedEdgeLabels t (squareExtendedInternalEdge f) = squareGraphEdgeLabels t f := rfl
@[simp] theorem squareExtendedEdgeLabels_perimeter [Group G] (t : SquareBondLabels W H G)
    (ℓ : SquarePerimeterLeg W H) :
    squareExtendedEdgeLabels t (squareExtendedPerimeterEdge ℓ) = 1 := rfl
private def openPhysSite (x : SqVert W H) : squareOpenSiteSet W H := ⟨some x, ⟨x, rfl⟩⟩
private theorem hneq_horiz (b : SquareHorizBond W H) :
    (Sum.inl (b.1.castSucc, b.2) : SquareExtendedVertex W H) ≠
      (squareOpenBondEquiv W H (.horiz b)).val.2 := fun h => by
  have := congrArg (fun | Sum.inl p => p.1.val | Sum.inr _ => 0) h
  simp [squareOpenBondEquiv, squareExtendedInternalEdge, squareLatticeRightEdge] at this
private theorem hneq_vert (b : SquareVertBond W H) :
    (Sum.inl (b.1, b.2.castSucc) : SquareExtendedVertex W H) ≠
      (squareOpenBondEquiv W H (.vert b)).val.2 := fun h => by
  have := congrArg (fun | Sum.inl p => p.2.val | Sum.inr _ => 0) h
  simp [squareOpenBondEquiv, squareExtendedInternalEdge, squareLatticeUpEdge] at this
private def openToSiteCfg [Group G] (t : SquareBondLabels W H G) (ξ : IncPhys W H → G) :
    OpenSiteCfg W H G := fun ⟨v, hv⟩ p => match v, hv, p with
  | some x, _, p => regularTwistedLabels (squareExtendedEdgeLabels t) (.inl x)
      (fun f => ξ ⟨f.val, squareExtendedGraph_edge_incident_phys f.val⟩)
      ((squareExtendedToOpenIncidentEquiv x).symm p)
  | none, hv, _ => absurd hv (by simp [squareOpenSiteSet])
private def openBondPick (η : OpenSiteCfg W H G) : SquareOpenBond W H → G
  | .horiz b => η (openPhysSite (b.1.castSucc, b.2)) ⟨(.horiz b, false), rfl⟩
  | .vert b => η (openPhysSite (b.1, b.2.castSucc)) ⟨(.vert b, true), rfl⟩
  | .leftBdy y => η (openPhysSite (0, y)) ⟨(.leftBdy y, true), rfl⟩
  | .rightBdy y => η (openPhysSite (Fin.last W, y)) ⟨(.rightBdy y, false), rfl⟩
  | .topBdy x => η (openPhysSite (x, Fin.last H)) ⟨(.topBdy x, true), rfl⟩
  | .bottomBdy x => η (openPhysSite (x, 0)) ⟨(.bottomBdy x, false), rfl⟩
private def openOfSiteCfg (η : OpenSiteCfg W H G) (e : IncPhys W H) : G :=
  match squareExtendedEdgeEquiv W H e.val with
  | .inl f => openBondPick η ((squareOpenBondEquiv W H).symm (squareExtendedInternalEdge f))
  | .inr ℓ => openBondPick η (perimOpenEndpoint ℓ).1
private theorem openOfSiteCfg_apply_equiv (η : OpenSiteCfg W H G) (b : SquareOpenBond W H) :
    openOfSiteCfg η ⟨squareOpenBondEquiv W H b, squareExtendedGraph_edge_incident_phys _⟩ =
      openBondPick η b := by
  cases b with
  | horiz b =>
    exact congrArg (openBondPick η) ((squareOpenBondEquiv W H).symm_apply_apply (.horiz b))
  | vert b =>
    exact congrArg (openBondPick η) ((squareOpenBondEquiv W H).symm_apply_apply (.vert b))
  | leftBdy _ | rightBdy _ | topBdy _ | bottomBdy _ => rfl
private theorem openOfSiteCfg_openToSiteCfg [Group G] (t : SquareBondLabels W H G)
    (ξ : IncPhys W H → G) : openOfSiteCfg (openToSiteCfg t ξ) = ξ := by
  funext ⟨e, _⟩; obtain ⟨b, rfl⟩ := (squareOpenBondEquiv W H).surjective e
  rw [openOfSiteCfg_apply_equiv]
  cases b <;> dsimp only [openBondPick, openToSiteCfg, openPhysSite, regularTwistedLabels,
    squareExtendedToOpenIncidentEquiv, Equiv.coe_fn_symm_mk]
  · simp only [hneq_horiz, ↓reduceIte]
  · simp only [hneq_vert, ↓reduceIte]
  all_goals simp [squareOpenBondEquiv, squareExtendedPerimeterEdge]
private theorem graphOpenRegionNetwork_congr_eq [Fintype G]
    (a : (v : SquareExtendedVertex W H) →
      (IncidentEdge (squareExtendedGraph W H) v → G) → Fin d → ℂ)
    {Q P : Finset (SquareExtendedVertex W H)} (hQP : Q = P) (θ : BdyExt P → G)
    (σ : RegionPhysicalConfig (d := d) P) : graphOpenRegionNetwork a P θ σ =
      graphOpenRegionNetwork a Q (fun f => θ ⟨f.val, hQP ▸ f.property⟩)
        (fun v => σ ⟨v.val, hQP ▸ v.property⟩) := by
  subst hQP; rfl
variable [Group G] [Fintype G] [DecidableEq G]
private theorem squareExtendedSite_translation (A : SqTensor W H d G)
    (hA : ∀ v, IsGIsometric (torusLegRep (leftRegularMatrix G)) (siteMap (A v))) (g : G)
    (v : SquareExtendedVertex W H) (η : IncidentEdge (squareExtendedGraph W H) v → G)
    (s : Fin d) : squareExtendedSite A v (fun f => g * η f) s = squareExtendedSite A v η s := by
  cases v with | inl x => exact (hA x).torusRegularSite_translation g _ _ _ _ s | inr _ => rfl
private theorem squareExtendedSite_exists_localGram (A : SqTensor W H d G)
    (hA : ∀ v, IsGIsometric (torusLegRep (leftRegularMatrix G)) (siteMap (A v))) :
    ∃ c : SquareExtendedVertex W H → ℝ, (∀ v, 0 < c v) ∧
      ∀ (v : {v : SquareExtendedVertex W H // v ∈ squareExtendedPhysRegion W H})
        (η θ : IncidentEdge (squareExtendedGraph W H) v.val → G),
        (∑ s : Fin d, star (squareExtendedSite A v.val η s) * squareExtendedSite A v.val θ s) =
          ((c v.val : ℂ) / (Fintype.card G : ℂ)) *
            ∑ g : G, if η = (fun f => g * θ f) then (1 : ℂ) else 0 := by
  classical
  choose c₀ hc₀ hgram using fun x => (hA x).exists_torusRegularSiteGram
  refine ⟨fun | .inl x => c₀ x | .inr _ => 1, fun | .inl x => hc₀ x | .inr _ => zero_lt_one, ?_⟩
  rintro ⟨x | ℓ, hv⟩ η θ
  · let tup (f : IncidentEdge (squareExtendedGraph W H) (.inl x) → G) :=
      (f ((squareExtendedIncidentEquiv x).symm 0), f ((squareExtendedIncidentEquiv x).symm 1),
       f ((squareExtendedIncidentEquiv x).symm 2), f ((squareExtendedIncidentEquiv x).symm 3))
    have hEq (g : G) : tup η = g • tup θ ↔ η = fun f => g * θ f :=
      ⟨fun h => funext fun f => by
        obtain ⟨i, rfl⟩ := (squareExtendedIncidentEquiv x).symm.surjective f
        simp only [tup, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq] at h; fin_cases i <;> tauto,
       fun h => by rw [h]; rfl⟩
    simpa only [squareExtendedSite, hEq] using hgram x (tup η) (tup θ)
  · simp [squareExtendedPhysRegion] at hv
open Classical in
private theorem openBond_prod_eq_ite (t : SquareBondLabels W H G)
    (θ : SquareOpenBoundaryConfig W H G) (η : OpenSiteCfg W H G) :
    (∏ e : SquareOpenBond W H, openBondFactor squareOpenTail squareOpenHead
      (squareOpenSiteSet W H) (squareOpenBondMatrices (leftRegularMatrix G) t) θ η e) =
      if η = openToSiteCfg t (openOfSiteCfg η) ∧
          (fun f : BdyExt (squareExtendedPhysRegion W H) =>
            openOfSiteCfg η ⟨f.val, ManyBody.isRegionBoundaryEdge_touches _ f.property⟩) =
          (fun e => θ ((squareOpenBoundaryEndpointEquiv W H).symm
            (squareExtendedPhysBoundaryEquiv W H e)))
      then (1 : ℂ) else 0 := by
  have hto (ξ) (x) (p) : openToSiteCfg t ξ (openPhysSite x) p =
      if (Sum.inl x : SquareExtendedVertex W H) = (squareOpenBondEquiv W H p.val.1).val.2 then
        squareExtendedEdgeLabels t (squareOpenBondEquiv W H p.val.1) *
          ξ ⟨squareOpenBondEquiv W H p.val.1, squareExtendedGraph_edge_incident_phys _⟩
      else ξ ⟨squareOpenBondEquiv W H p.val.1, squareExtendedGraph_edge_incident_phys _⟩ := rfl
  have hhor (b : SquareHorizBond W H) : openToSiteCfg t (openOfSiteCfg η)
      (openPhysSite (b.1.succ, b.2)) ⟨(.horiz b, true), rfl⟩ =
      t.1 b * η (openPhysSite (b.1.castSucc, b.2)) ⟨(.horiz b, false), rfl⟩ := by
    have h : (Sum.inl (b.1.succ, b.2) : SquareExtendedVertex W H) =
        (squareOpenBondEquiv W H (.horiz b)).val.2 := congrArg Sum.inl (Prod.ext rfl rfl)
    simp only [hto, openOfSiteCfg_apply_equiv, h, ↓reduceIte]
    simp [openBondPick, openPhysSite, squareOpenBondEquiv, squareGraphEdgeLabels_rightEdge]
  have hver (b : SquareVertBond W H) : openToSiteCfg t (openOfSiteCfg η)
      (openPhysSite (b.1, b.2.succ)) ⟨(.vert b, false), rfl⟩ =
      (t.2 b)⁻¹ * η (openPhysSite (b.1, b.2.castSucc)) ⟨(.vert b, true), rfl⟩ := by
    have h : (Sum.inl (b.1, b.2.succ) : SquareExtendedVertex W H) =
        (squareOpenBondEquiv W H (.vert b)).val.2 := congrArg Sum.inl (Prod.ext rfl rfl)
    simp only [hto, openOfSiteCfg_apply_equiv, h, ↓reduceIte]
    simp [openBondPick, openPhysSite, squareOpenBondEquiv, squareGraphEdgeLabels_upEdge]
  let θL (ℓ) := θ ((squareOpenBoundaryEndpointEquiv W H).symm ℓ)
  have hfac (e : SquareOpenBond W H) : openBondFactor squareOpenTail squareOpenHead
      (squareOpenSiteSet W H) (squareOpenBondMatrices (leftRegularMatrix G) t) θ η e =
      if (match e with
        | .horiz b => η (openPhysSite (b.1.succ, b.2)) ⟨(.horiz b, true), rfl⟩ =
            t.1 b * η (openPhysSite (b.1.castSucc, b.2)) ⟨(.horiz b, false), rfl⟩
        | .vert b => η (openPhysSite (b.1, b.2.succ)) ⟨(.vert b, false), rfl⟩ =
            (t.2 b)⁻¹ * η (openPhysSite (b.1, b.2.castSucc)) ⟨(.vert b, true), rfl⟩
        | .leftBdy y => openBondPick η (.leftBdy y) = θL (.left y)
        | .rightBdy y => openBondPick η (.rightBdy y) = θL (.right y)
        | .topBdy x => openBondPick η (.topBdy x) = θL (.top x)
        | .bottomBdy x => openBondPick η (.bottomBdy x) = θL (.bottom x))
      then (1 : ℂ) else 0 := by
    cases e <;> simp only [openBondFactor, openBondPick, openPhysSite, squareOpenTail, θL,
      squareOpenHead, squareOpenSiteSet, squareOpenBondMatrices, leftRegularMatrix_apply,
      squareOpenBoundaryEndpointEquiv, perimOpenEndpoint, Set.mem_range, exists_apply_eq_apply,
      reduceCtorEq, exists_false, ↓reduceDIte, eq_inv_mul_iff_mul_eq] <;>
      congr 1
    exact propext eq_comm
  simp_rw [hfac, Fintype.prod_boole]; congr 1; apply propext; constructor
  · intro hall; refine ⟨funext fun ⟨v, hv⟩ => funext fun ⟨⟨e, dir⟩, hp⟩ => ?_, funext fun f => ?_⟩
    · rcases hv with ⟨x, rfl⟩
      change _ = openToSiteCfg t (openOfSiteCfg η) (openPhysSite x) ⟨(e, dir), hp⟩
      cases e with
      | horiz b =>
        cases dir <;> cases Option.some.inj hp
        · rw [hto, openOfSiteCfg_apply_equiv]; simp [hneq_horiz b, openBondPick, openPhysSite]
        · rw [hhor b]; exact hall (.horiz b)
      | vert b =>
        cases dir <;> cases Option.some.inj hp
        · rw [hver b]; exact hall (.vert b)
        · rw [hto, openOfSiteCfg_apply_equiv]; simp [hneq_vert b, openBondPick, openPhysSite]
      | leftBdy _ | rightBdy _ | topBdy _ | bottomBdy _ =>
        cases dir <;> cases hp
        rw [hto, openOfSiteCfg_apply_equiv]; simp [openBondPick, openPhysSite,
          squareOpenBondEquiv, squareExtendedPerimeterEdge]
    · obtain ⟨ℓ, rfl⟩ := (squareExtendedPhysBoundaryEquiv W H).symm.surjective f
      simp only [Equiv.apply_symm_apply]; have hℓ := hall (perimOpenEndpoint ℓ).1
      cases ℓ <;> exact hℓ
  · rintro ⟨hη, hθ⟩ e; have hbdy (ℓ) := congrFun hθ ((squareExtendedPhysBoundaryEquiv W H).symm ℓ)
    cases e with
    | horiz b => dsimp only; rw [← hhor b]; exact congrFun (congrFun hη _) _
    | vert b => dsimp only; rw [← hver b]; exact congrFun (congrFun hη _) _
    | leftBdy y => exact hbdy (.left y)     | rightBdy y => exact hbdy (.right y)
    | topBdy x => exact hbdy (.top x)       | bottomBdy x => exact hbdy (.bottom x)
open scoped Classical in
/-- **Entrywise open-boundary contraction identity:** `squareOpenCoefficient` with
`leftRegularMatrix G` equals `graphOpenRegionNetwork` on `squareExtendedPhysRegion W H`.
Source: SCP10, Definition 6.13 and Lemma 6.14. -/
theorem squareOpenCoefficient_eq_graphOpenRegionNetwork
    (A : SquareLatticeVertex (W + 1) (H + 1) → G → G → G → G → Fin d → ℂ)
    (t : SquareBondLabels W H G) (σ : SquareLatticeVertex (W + 1) (H + 1) → Fin d)
    (θ : SquareOpenBoundaryConfig W H G) :
    squareOpenCoefficient A σ (squareOpenBondMatrices (leftRegularMatrix G) t) θ =
      graphOpenRegionNetwork
        (regularTwistedSite (squareExtendedSite A) (squareExtendedEdgeLabels t))
        (squareExtendedPhysRegion W H)
        (fun e => θ ((squareOpenBoundaryEndpointEquiv W H).symm
          (squareExtendedPhysBoundaryEquiv W H e)))
        (fun v => σ (squareExtendedPhysVertexEquiv W H v)) := by
  rw [squareOpenCoefficient, openCoefficient, graphOpenRegionNetwork]
  simp_rw [openBond_prod_eq_ite, ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ)
    (g := fun η => openOfSiteCfg η) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_equiv (Equiv.refl _) (fun _ => by simp) fun ξ _ => ?_
  dsimp only [Equiv.refl_apply]; rw [Finset.sum_eq_single (openToSiteCfg t ξ)]
  · simp only [openOfSiteCfg_openToSiteCfg, true_and]; split_ifs
    · refine Fintype.prod_equiv
        { toFun := fun | ⟨some x, _⟩ => (squareExtendedPhysVertexEquiv W H).symm x
                       | ⟨none, hv⟩ => absurd hv (by simp [squareOpenSiteSet])
          invFun := fun v => openPhysSite (squareExtendedPhysVertexEquiv W H v)
          left_inv := fun
            | ⟨some _, _⟩ => rfl | ⟨none, hv⟩ => absurd hv (by simp [squareOpenSiteSet])
          right_inv := fun | ⟨.inl _, _⟩ => rfl
                           | ⟨.inr _, hv⟩ => absurd hv (by simp [squareExtendedPhysRegion]) }
        _ _ fun | ⟨none, hv⟩ => absurd hv (by simp [squareOpenSiteSet]) | ⟨some _, _⟩ => rfl
    · rfl
  · exact fun η hη hne => ite_eq_right_iff.mpr fun h =>
      (hne (h.1.trans (congrArg (openToSiteCfg t) (Finset.mem_filter.mp hη).2))).elim
  · exact fun hnot => (hnot (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, openOfSiteCfg_openToSiteCfg t ξ⟩)).elim
end ExtendedGraphContraction
section OpenBoundaryDensity
variable {W H d : ℕ} {G : Type*} [Group G] [Fintype G] [DecidableEq G]

/-- Physical state of the open `(W + 1) × (H + 1)` square-lattice regular PEPS with native bond
labels `t` and arbitrary (possibly correlated) perimeter boundary tensor `B`.
Source: SCP10, arXiv:1001.3807v3, lines 2166–2214. -/
def squareOpenBoundaryState
    (A : SquareLatticeVertex (W + 1) (H + 1) → G → G → G → G → Fin d → ℂ)
    (t : SquareBondLabels W H G) (B : SquareOpenBoundaryConfig W H G → ℂ) :
    (SquareLatticeVertex (W + 1) (H + 1) → Fin d) → ℂ :=
  fun σ => squareOpenBoundaryContraction A σ (squareOpenBondMatrices (leftRegularMatrix G) t) B

/-- Simultaneous left group-averaging projection `Π_G B` of a perimeter boundary tensor `B`. -/
def squarePerimeterAverage (B : SquareOpenBoundaryConfig W H G → ℂ) :
    SquareOpenBoundaryConfig W H G → ℂ :=
  fun θ => (Fintype.card G : ℂ)⁻¹ * ∑ g : G, B (g • θ)
private def regionInlEquiv (S : Finset (SqVert W H)) :
    RegionPhysicalConfig (d := d) S ≃ RegionPhysicalConfig (d := d) (rExt S) :=
  Equiv.piCongrLeft' (fun _ => Fin d)
    { toFun := fun v => ⟨.inl v.val, Finset.mem_image_of_mem Sum.inl v.property⟩
      invFun := fun | ⟨.inl x, hv⟩ => ⟨x, by simpa [rExt] using hv⟩
                    | ⟨.inr _, hv⟩ => absurd hv (by simp [rExt])
      left_inv := fun _ => rfl
      right_inv := fun | ⟨.inl _, _⟩ => rfl | ⟨.inr _, hv⟩ => absurd hv (by simp [rExt]) }
omit [DecidableEq G] in
private theorem regularRegionGramScalar_ne_zero {V : Type*} [Fintype V] [LinearOrder V]
    {Γ : SimpleGraph V} [DecidableRel Γ.Adj] (c : V → ℝ) (hc : ∀ v, 0 < c v) (R : Finset V) :
    regularRegionGramScalar (Γ := Γ) (G := G) (fun v => (c v : ℂ)) R ≠ 0 :=
  div_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun v _ =>
    Complex.ofReal_ne_zero.mpr (ne_of_gt (hc v.val)))
    (pow_ne_zero _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)))
    (pow_ne_zero _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
private theorem dot_star_self_eq_zero_iff {ι : Type*} [Fintype ι] (f : ι → ℂ) :
    star f ⬝ᵥ f = 0 ↔ f = 0 :=
  ⟨fun h => funext fun i => norm_eq_zero.mp (sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg ‖f j‖).mp (by
      simpa only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.zero_re, Complex.star_def,
        Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re] using congrArg Complex.re h)
      i (Finset.mem_univ i))), by rintro rfl; simp⟩
private theorem dot_star_mulVec_self {α β : Type*} [Fintype α] [Fintype β]
    (M : Matrix α β ℂ) (v : β → ℂ) :
    star (M *ᵥ v) ⬝ᵥ (M *ᵥ v) = star v ⬝ᵥ ((M.conjTranspose * M) *ᵥ v) := by
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
omit [Group G] [DecidableEq G] in
private theorem regularOpenRegionMatrix_apply_eq_network {V : Type*} [Fintype V] [LinearOrder V]
    {Γ : SimpleGraph V} [DecidableRel Γ.Adj]
    (a : (v : V) → (IncidentEdge Γ v → G) → Fin d → ℂ) (R : Finset V) {b : ℕ}
    (e : {f : Edge Γ // IsRegionBoundaryEdge R f} ≃ Fin b)
    (σ : RegionPhysicalConfig (d := d) R) (x : Fin b → G) :
    regularOpenRegionMatrix a R e σ x = graphOpenRegionNetwork a R (fun f => x (e f)) σ :=
  openRegionWeight_groupBondTensor_eq_graphOpenRegionNetwork a R (fun f => x (e f)) σ

/-- **Exact vacuum nonvanishing:** the open-boundary regular `G`-isometric PEPS vacuum state is
nonzero iff `squarePerimeterAverage B ≠ 0`. Source: SCP10, Definition 6.1, lines 2166–2214. -/
theorem squareOpenBoundaryState_vacuum_ne_zero_iff
    (A : SquareLatticeVertex (W + 1) (H + 1) → G → G → G → G → Fin d → ℂ)
    (hA : ∀ v, IsGIsometric (torusLegRep (leftRegularMatrix G)) (siteMap (A v)))
    (B : SquareOpenBoundaryConfig W H G → ℂ) :
    squareOpenBoundaryState A 1 B ≠ 0 ↔ squarePerimeterAverage B ≠ 0 := by
  classical
  let P := squareExtendedPhysRegion W H; let b := Fintype.card (SquarePerimeterLeg W H)
  let eLeg := Fintype.equivFinOfCardEq (α := SquarePerimeterLeg W H)
    (Nat.sub_add_cancel (Fintype.card_pos_iff.mpr ⟨.left 0⟩)).symm
  let eB := (squareExtendedPhysBoundaryEquiv W H).trans eLeg
  let eΘ := ((squareOpenBoundaryEndpointEquiv W H).trans eLeg).arrowCongr (Equiv.refl G)
  let Bfin : (Fin (b - 1 + 1) → G) → ℂ := fun x => B (eΘ.symm x)
  let M := regularOpenRegionMatrix (squareExtendedSite A) P eB
  have hstate (σ : SqVert W H → Fin d) : squareOpenBoundaryState A 1 B σ =
      (M *ᵥ Bfin) (fun v => σ (squareExtendedPhysVertexEquiv W H v)) := by
    rw [squareOpenBoundaryState, squareOpenBoundaryContraction, ← eΘ.symm.sum_comp]
    simp only [Matrix.mulVec, dotProduct, M, Bfin]; refine Finset.sum_congr rfl fun x _ => ?_
    rw [squareOpenCoefficient_eq_graphOpenRegionNetwork, squareExtendedEdgeLabels_one,
      regularTwistedSite_one, regularOpenRegionMatrix_apply_eq_network, mul_comm]
    exact congrArg (· * B (eΘ.symm x)) (congrArg (fun θ' => graphOpenRegionNetwork
      (squareExtendedSite A) P θ' (fun v => σ (squareExtendedPhysVertexEquiv W H v)))
      (funext fun f => by simp [eΘ, eB, Equiv.arrowCongr]))
  obtain ⟨c, hc, hlocal⟩ := squareExtendedSite_exists_localGram A hA
  have hgram := regularOpenRegionMatrix_gram_of_connected (squareExtendedSite A)
    (fun v => (c v : ℂ)) P ((connected_squareLatticeGraph (m := W + 1) (n := H + 1)
      (Nat.succ_pos W) (Nat.succ_pos H)).map ⟨fun x => (squareExtendedPhysVertexEquiv W H).symm x,
        fun h => h⟩ (squareExtendedPhysVertexEquiv W H).symm.surjective) eB hlocal
  have hproj (x) : (regularBoundaryProjector (G := G) (b - 1 + 1) *ᵥ Bfin) x =
      squarePerimeterAverage B (eΘ.symm x) := by
    rw [show regularBoundaryProjector (G := G) (b - 1 + 1) *ᵥ Bfin =
        (regularBoundaryRepresentation (G := G) (b - 1 + 1)).averageMap Bfin by
      rw [← Matrix.mulVecLin_apply, regularBoundaryProjector, LinearMap.mulVecLin_toMatrix'],
      Representation.averageMap_apply_eq_sum]
    simp only [Pi.smul_apply, Finset.sum_apply, regularBoundaryRepresentation_apply, invOf_eq_inv,
      smul_eq_mul, squarePerimeterAverage, Bfin]; rw [← Equiv.sum_comp (Equiv.inv G)]
    refine congrArg (HMul.hMul (_ : ℂ)) ?_
    exact Finset.sum_congr rfl fun g _ => by simp only [Equiv.inv_apply, inv_inv]; congr 1
  have hnorm : star (squareOpenBoundaryState A 1 B) ⬝ᵥ squareOpenBoundaryState A 1 B =
      regularRegionGramScalar (Γ := squareExtendedGraph W H) (G := G) (fun v => (c v : ℂ)) P *
        (star (squarePerimeterAverage B) ⬝ᵥ squarePerimeterAverage B) := by
    rw [show star (squareOpenBoundaryState A 1 B) ⬝ᵥ squareOpenBoundaryState A 1 B =
        star (M *ᵥ Bfin) ⬝ᵥ (M *ᵥ Bfin) by
      rw [dotProduct, dotProduct, ← ((squareExtendedPhysVertexEquiv W H).symm.arrowCongr
        (Equiv.refl (Fin d))).sum_comp]
      exact Finset.sum_congr rfl fun σ _ => by rw [Pi.star_apply, Pi.star_apply, hstate σ]; rfl,
      dot_star_mulVec_self, hgram, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    refine congrArg (HMul.hMul (_ : ℂ)) ?_
    rw [show star Bfin ⬝ᵥ (regularBoundaryProjector (G := G) (b - 1 + 1) *ᵥ Bfin) =
        star (regularBoundaryProjector (G := G) (b - 1 + 1) *ᵥ Bfin) ⬝ᵥ _ by
      rw [dot_star_mulVec_self, regularBoundaryProjector_conjTranspose,
        regularBoundaryProjector_mul_self], dotProduct, dotProduct, ← eΘ.symm.sum_comp]
    exact Finset.sum_congr rfl fun x _ => by simp [hproj]
  rw [ne_eq, ne_eq, ← dot_star_self_eq_zero_iff (squareOpenBoundaryState A 1 B),
    ← dot_star_self_eq_zero_iff (squarePerimeterAverage B), hnorm, mul_eq_zero,
    or_iff_right (regularRegionGramScalar_ne_zero c hc P)]
omit [DecidableEq G] in
private theorem subgroup_average_sum_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Subgroup G) [DecidablePred (· ∈ H)] (B : (ι → G) → ℂ)
    (hB : (fun θ => (Fintype.card G : ℂ)⁻¹ * ∑ g : G, B (g • θ)) ≠ 0) :
    (∑ x : G, if x ∈ H then ∑ θ : ι → G, star (B (x • θ)) * B θ else 0) ≠ 0 := by
  classical
  let avgH : (ι → G) → ℂ := fun θ => ∑ x : H, B (x.val • θ)
  have havgH_ne : avgH ≠ 0 := fun h0 => hB <| funext fun θ => by
    have hsum : (Fintype.card H : ℂ) * ∑ g : G, B (g • θ) = 0 :=
      calc _ = ∑ _ : H, ∑ g : G, B (g • θ) := by simp
        _ = ∑ x : H, ∑ g : G, B ((x.val * g) • θ) := Finset.sum_congr rfl fun x _ =>
            (Equiv.sum_comp (Equiv.mulLeft x.val) (fun g => B (g • θ))).symm
        _ = ∑ g : G, ∑ x : H, B (x.val • (g • θ)) := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [mul_smul]
        _ = 0 := Finset.sum_eq_zero fun g _ => congrFun h0 (g • θ)
    simp [(mul_eq_zero.mp hsum).resolve_left (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
  have hident : (Fintype.card H : ℂ) *
      (∑ x : G, if x ∈ H then ∑ θ : ι → G, star (B (x • θ)) * B θ else 0) =
      star avgH ⬝ᵥ avgH := by
    rw [← Finset.sum_filter, show (∑ x ∈ Finset.univ.filter (· ∈ H),
        ∑ θ : ι → G, star (B (x • θ)) * B θ) = ∑ x : H, ∑ θ : ι → G, star (B (x.val • θ)) * B θ from
      Finset.sum_bij (fun x hx => ⟨x, (Finset.mem_filter.mp hx).2⟩) (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun x _ => ⟨x.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.property⟩, rfl⟩)
        (fun _ _ => rfl)]
    calc _ = ∑ _ : H, ∑ x : H, ∑ θ : ι → G, star (B (x.val • θ)) * B θ := by simp
      _ = ∑ y : H, ∑ x : H, ∑ θ : ι → G, star (B ((x.val * y.val⁻¹) • θ)) * B θ :=
          Finset.sum_congr rfl fun y _ => (Equiv.sum_comp (Equiv.mulRight y⁻¹) fun z : H =>
            ∑ θ : ι → G, star (B (z.val • θ)) * B θ).symm
      _ = ∑ y : H, ∑ x : H, ∑ θ : ι → G, star (B (x.val • θ)) * B (y.val • θ) :=
          Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by
            rw [← Equiv.sum_comp (MulAction.toPermHom G (ι → G) y.val)]
            exact Finset.sum_congr rfl fun θ _ => by
              simp only [MulAction.toPermHom_apply, MulAction.toPerm_apply, mul_smul, inv_smul_smul]
      _ = _ := by
          rw [Finset.sum_comm]; conv_lhs => arg 2; ext x; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          simp only [dotProduct, Pi.star_apply, avgH, star_sum, Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  intro hzero; rw [hzero, mul_zero] at hident
  exact havgH_ne ((dot_star_self_eq_zero_iff avgH).mp hident.symm)
private def eR (R : Finset (SqVert W H)) := Fintype.equivFin (BdyExt (rExt R))
private def eS (R : Finset (SqVert W H)) := Fintype.equivFin (BdyExt (sExt R))
private def openRegionCutMap (A : SqTensor W H d G) (R : Finset (SqVert W H)) :=
  (regularOpenRegionMatrix (squareExtendedSite A) (rExt R) (eR R)).submatrix (regionInlEquiv R) id
private def sextJoinPair {R : Finset (SqVert W H)} (hR : IsSquareInteriorMargin R)
    (μ : Fin (Fintype.card (BdyExt (rExt R))) → G) (θ : SquarePerimeterLeg W H → G) :
    Fin (Fintype.card (BdyExt (sExt R))) → G :=
  fun j => match squareExtendedComplBoundaryEquiv hR ((eS R).symm j) with
    | .inl f => μ (eR R f) | .inr ℓ => θ ℓ
private def openCompMat (A : SqTensor W H d G) (t : SquareBondLabels W H G)
    (R : Finset (SqVert W H)) (hR : IsSquareInteriorMargin R)
    (B : SquareOpenBoundaryConfig W H G → ℂ) :
    Matrix (RegionPhysicalConfig (d := d) (Finset.univ \ R))
      (Fin (Fintype.card (BdyExt (rExt R))) → G) ℂ :=
  Matrix.of fun τ μ => ∑ θ : SquarePerimeterLeg W H → G,
    B (((squareOpenBoundaryEndpointEquiv W H).arrowCongr (Equiv.refl G)).symm θ) *
      regularTwistedOpenRegionMatrix (squareExtendedSite A) (squareExtendedEdgeLabels t) (sExt R)
        (eS R) (regionInlEquiv _ τ) (sextJoinPair hR μ θ)
private theorem weighted_cut_gram_eq_smul
    {α β δ ι : Type*} [Fintype β] [Fintype δ] [Fintype ι] [DecidableEq ι] {m k : ℕ}
    (MR : Matrix α (Fin m → G) ℂ) (MS : Matrix δ (Fin k → G) ℂ) (eτ : β ≃ δ)
    (Bleg : (ι → G) → ℂ) (joinPair : (Fin m → G) → (ι → G) → (Fin k → G)) (γS : ℂ)
    (Hu : Subgroup G) [DecidablePred (· ∈ Hu)]
    (hgramS : MS.conjTranspose * MS =
      γS • regularBoundaryWeightedTranslation k (fun x => if x ∈ Hu then (1 : ℂ) else 0))
    (hjoin_eq : ∀ (x : G) μ₂ μ₁ θ₂ θ₁,
      joinPair μ₂ θ₂ = x • joinPair μ₁ θ₁ ↔ μ₂ = x • μ₁ ∧ θ₂ = x • θ₁)
    (hMR_trans : ∀ (x : G) σ μ, MR σ (x • μ) = MR σ μ) :
    let N : Matrix β (Fin m → G) ℂ :=
      Matrix.of fun τ μ => ∑ θ : ι → G, Bleg θ * MS (eτ τ) (joinPair μ θ)
    let w : G → ℂ := fun x => if x ∈ Hu then ∑ θ : ι → G, star (Bleg (x • θ)) * Bleg θ else 0
    (MR * N.transpose) * (MR * N.transpose).conjTranspose =
      (γS * ∑ x : G, w x) • (MR * MR.conjTranspose) := by
  classical
  intro N w
  have hNN (μ₂ μ₁ : Fin m → G) :
      (N.conjTranspose * N) μ₂ μ₁ = γS * ∑ x : G, if μ₂ = x • μ₁ then w x else 0 := by
    rw [Matrix.mul_apply]; simp only [Matrix.conjTranspose_apply, N, Matrix.of_apply, star_sum,
      star_mul']; simp_rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    trans γS * ∑ θ₂, ∑ θ₁, ∑ x : G, star (Bleg θ₂) * Bleg θ₁ *
        (if μ₂ = x • μ₁ ∧ θ₂ = x • θ₁ then (if x ∈ Hu then (1 : ℂ) else 0) else 0)
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun θ₂ _ => ?_
      rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun θ₁ _ => ?_
      rw [show (∑ i : β, star (Bleg θ₂) * star (MS (eτ i) (joinPair μ₂ θ₂)) *
            (Bleg θ₁ * MS (eτ i) (joinPair μ₁ θ₁))) = star (Bleg θ₂) * Bleg θ₁ *
              ((MS.conjTranspose * MS) (joinPair μ₂ θ₂) (joinPair μ₁ θ₁)) by
          rw [Matrix.mul_apply, ← eτ.sum_comp, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by simp only [Matrix.conjTranspose_apply]; ring,
        hgramS]
      simp only [Matrix.smul_apply, smul_eq_mul, regularBoundaryWeightedTranslation_apply,
        hjoin_eq, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    · rw [← Finset.mul_sum]; congr 1; rw [Finset.sum_comm]
      conv_lhs => arg 2; ext θ₁; rw [Finset.sum_comm]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hμ : μ₂ = x • μ₁
      · by_cases hx : x ∈ Hu
        · simp only [hμ, hx, ↓reduceIte, true_and, mul_ite, mul_one, mul_zero, w]
          exact Finset.sum_congr rfl fun θ₁ _ => by
            rw [Finset.sum_ite_eq' Finset.univ (x • θ₁) (fun θ₂ => star (Bleg θ₂) * Bleg θ₁)]
            simp only [Finset.mem_univ, ↓reduceIte]
        · simp [hμ, hx, w]
      · simp [hμ]
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc N.transpose,
    Matrix.conjTranspose_transpose_eq_transpose_conjTranspose, ← Matrix.transpose_mul]
  ext σ₁ σ₂; rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
  trans γS * ∑ μ₁, ∑ μ₂, ∑ x : G, if μ₂ = x • μ₁ then w x * (MR σ₁ μ₁ * star (MR σ₂ μ₂)) else 0
  · simp only [Finset.mul_sum]; refine Finset.sum_congr rfl fun μ₁ _ => ?_
    rw [Matrix.mul_apply, Finset.mul_sum]; refine Finset.sum_congr rfl fun μ₂ _ => ?_
    rw [Matrix.transpose_apply, Matrix.conjTranspose_apply, hNN μ₂ μ₁]
    simp only [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
  · rw [mul_assoc]; congr 1; rw [Finset.sum_comm]
    conv_lhs => arg 2; ext μ₂; rw [Finset.sum_comm]
    rw [Finset.sum_comm]; simp_rw [Matrix.conjTranspose_apply]; rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => ?_; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ₁ _ => ?_
    rw [Finset.sum_ite_eq' Finset.univ (x • μ₁) (fun μ₂ => w x * (MR σ₁ μ₁ * star (MR σ₂ μ₂)))]
    simp only [Finset.mem_univ, ↓reduceIte, hMR_trans x σ₂]
omit [Fintype G] [DecidableEq G] in
private theorem sextJoinPair_eq_smul_iff {R : Finset (SqVert W H)} (hR : IsSquareInteriorMargin R)
    (x : G) (μ₂ μ₁) (θ₂ θ₁ : SquarePerimeterLeg W H → G) :
    sextJoinPair hR μ₂ θ₂ = x • sextJoinPair hR μ₁ θ₁ ↔ μ₂ = x • μ₁ ∧ θ₂ = x • θ₁ :=
  ⟨fun h => ⟨funext fun i => by
      simpa only [sextJoinPair, Pi.smul_apply, smul_eq_mul, Equiv.symm_apply_apply,
        Equiv.apply_symm_apply] using
        congrFun h (eS R ((squareExtendedComplBoundaryEquiv hR).symm (.inl ((eR R).symm i)))),
    funext fun ℓ => by
      simpa only [sextJoinPair, Pi.smul_apply, smul_eq_mul, Equiv.symm_apply_apply,
        Equiv.apply_symm_apply] using
        congrFun h (eS R ((squareExtendedComplBoundaryEquiv hR).symm (.inr ℓ)))⟩,
   fun ⟨h1, h2⟩ => funext fun j => by
     rw [h1, h2]; simp only [sextJoinPair, Pi.smul_apply, smul_eq_mul]
     cases squareExtendedComplBoundaryEquiv hR ((eS R).symm j) <;> rfl⟩
omit [Fintype G] [DecidableEq G] in
private theorem squareGraphEdgeLabels_eq_one_of_not_mem_crossedEdges (g : G)
    {a b : SquarePlaquette W H} (q : SquareDualPath a b)
    (e : Edge (squareLatticeGraph (W + 1) (H + 1))) (he : e ∉ squareDualPathCrossedEdges q) :
    squareGraphEdgeLabels (squareDualFluxLabels g q) e = 1 := by
  classical
  have hzero := squareDualPathCrossings_eq_zero_of_not_mem_crossedEdges q
  by_cases hh : IsHorizontalSquareLatticeEdge e
  · rw [ManyBody.horizontalSquareLatticeEdge_eq_rightEdge e hh] at he ⊢
    have := horizontalSquareLatticeEdge_coords e hh; have := e.val.2.1.isLt
    rw [squareGraphEdgeLabels_rightEdge (squareDualFluxLabels g q) ⟨e.val.1.1.val, by omega⟩
        e.val.1.2]
    simp [squareDualFluxLabels, squareFluxPowerLabels,
        hzero.1 (⟨e.val.1.1.val, by omega⟩, e.val.1.2) he]
  · have hv := (squareLatticeEdge_horizontal_or_vertical e).resolve_left hh
    rw [ManyBody.verticalSquareLatticeEdge_eq_upEdge e hv] at he ⊢
    have := verticalSquareLatticeEdge_coords e hv; have := e.val.2.2.isLt
    rw [squareGraphEdgeLabels_upEdge (squareDualFluxLabels g q) e.val.1.1 ⟨e.val.1.2.val, by omega⟩]
    simp [squareDualFluxLabels, squareFluxPowerLabels,
        hzero.2 (e.val.1.1, ⟨e.val.1.2.val, by omega⟩) he]
private theorem openBoundaryState_deform (A : SqTensor W H d G)
    (hA : ∀ v, IsGIsometric (torusLegRep (leftRegularMatrix G)) (siteMap (A v))) (g : G)
    {a b : SquarePlaquette W H} (p q : SquareDualPath a b)
    (B : SquareOpenBoundaryConfig W H G → ℂ) :
    squareOpenBoundaryState A (squareDualFluxLabels g q) B =
      squareOpenBoundaryState A (squareDualFluxLabels g p) B :=
  funext fun σ => squareDualPath_correlatedBoundary_eq p q (leftRegularMatrix G) A
    (fun v _ => (hA v).invariant) σ g B
section CutInternal
variable (A : SqTensor W H d G) (R : Finset (SqVert W H))
omit [DecidableEq G] in
private theorem openRegionCutMap_eq_twisted_network (t : SquareBondLabels W H G)
    (hu_R : ∀ f : ExtEdge W H, IsRegionIncidentEdge (rExt R) f → squareExtendedEdgeLabels t f = 1)
    (σ : RegionPhysicalConfig (d := d) R) (μ : BdyExt (rExt R) → G) :
    graphOpenRegionNetwork (regularTwistedSite (squareExtendedSite A)
        (squareExtendedEdgeLabels t)) (rExt R) μ (regionInlEquiv R σ) =
      openRegionCutMap A R σ (fun i => μ ((eR R).symm i)) := by
  classical
  rw [show openRegionCutMap A R σ (fun i => μ ((eR R).symm i)) =
      graphOpenRegionNetwork (squareExtendedSite A) (rExt R) μ (regionInlEquiv R σ) by
    simp only [openRegionCutMap, Matrix.submatrix_apply, id_eq,
      regularOpenRegionMatrix_apply_eq_network]
    exact congrArg (fun ν => graphOpenRegionNetwork (squareExtendedSite A) (rExt R) ν
      (regionInlEquiv R σ)) (funext fun f => by simp)]
  refine Finset.sum_congr rfl fun η _ => ?_; split_ifs
  · refine Finset.prod_congr rfl fun v _ => ?_; dsimp only [regularTwistedSite]
    refine congrFun (congrArg (squareExtendedSite A _) ?_) _
    funext f; simp [regularTwistedLabels, hu_R f.val (isRegionIncidentEdge_of_regionVertex _ v f)]
  · rfl
open scoped Classical in
private theorem openBoundary_cut_factorization (hR : IsSquareInteriorMargin R)
    (t : SquareBondLabels W H G)
    (hu_R : ∀ f : ExtEdge W H, IsRegionIncidentEdge (rExt R) f → squareExtendedEdgeLabels t f = 1)
    (B : SquareOpenBoundaryConfig W H G → ℂ) :
    regionPhysicalCutMatrix (squareOpenBoundaryState A t B) R =
      openRegionCutMap A R * (openCompMat A t R hR B).transpose := by
  let a := regularTwistedSite (squareExtendedSite A) (squareExtendedEdgeLabels t)
  let eJoin : RegionJoiningEdge (Γ := squareExtendedGraph W H) (rExt R) (sExt R) ≃ _ :=
    Equiv.subtypeEquivRight (squareExtendedGraph_joining_iff hR)
  let ePerim := (Equiv.subtypeEquivRight fun f => ManyBody.isRegionBoundaryEdge_congr
      (squareExtendedGraph_union_compl R) f).trans (squareExtendedPhysBoundaryEquiv W H)
  let eΘ := (squareOpenBoundaryEndpointEquiv W H).arrowCongr (Equiv.refl G)
  ext σ τ; simp only [regionPhysicalCutMatrix, squareOpenBoundaryState,
    squareOpenBoundaryContraction, ← eΘ.symm.sum_comp, Matrix.mul_apply, Matrix.transpose_apply,
    openCompMat, Matrix.of_apply, Finset.mul_sum]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun θ _ => ?_
  rw [squareOpenCoefficient_eq_graphOpenRegionNetwork]
  let σP : RegionPhysicalConfig (d := d) (rExt R ∪ sExt R) := fun v => assembleRegionσ R σ τ
    (squareExtendedPhysVertexEquiv W H ⟨v.val, squareExtendedGraph_union_compl R ▸ v.property⟩)
  let θP : BdyExt (rExt R ∪ sExt R) → G := fun f => θ (ePerim f)
  rw [show graphOpenRegionNetwork a (squareExtendedPhysRegion W H)
        (fun e => eΘ.symm θ ((squareOpenBoundaryEndpointEquiv W H).symm
          (squareExtendedPhysBoundaryEquiv W H e)))
        (fun v => assembleRegionσ R σ τ (squareExtendedPhysVertexEquiv W H v)) =
      graphOpenRegionNetwork a (rExt R ∪ sExt R) θP σP by
    rw [graphOpenRegionNetwork_congr_eq a (squareExtendedGraph_union_compl R)]
    exact congrArg (fun ν => graphOpenRegionNetwork a (rExt R ∪ sExt R) ν σP)
      (funext fun f => by simp [θP, eΘ, ePerim, Equiv.arrowCongr, Equiv.subtypeEquivRight_apply]),
    graphOpenRegionNetwork_union a (rExt R) (sExt R)
      (squareExtendedGraph_disjoint_compl R) θP σP, Finset.mul_sum]
  let eμ := (eJoin.trans (eR R)).arrowCongr (Equiv.refl G)
  refine Finset.sum_equiv eμ (fun _ => by simp only [Finset.mem_univ]) fun μ₀ _ => ?_
  rw [show μ₀ = eμ.symm (eμ μ₀) from (eμ.symm_apply_apply μ₀).symm]; generalize eμ μ₀ = μ
  have hσ (S : Finset (SqVert W H)) (hS : rExt S ⊆ rExt R ∪ sExt R)
      (f : RegionPhysicalConfig (d := d) S) (hf : ∀ x (hx : x ∈ S),
        assembleRegionσ R σ τ x = f ⟨x, hx⟩) :
      (fun v : {v // v ∈ rExt S} => σP ⟨v.val, hS v.property⟩) = regionInlEquiv S f :=
    funext fun ⟨v, hv⟩ => by rcases v with x | ℓ; · exact hf x (by simpa [rExt] using hv)
                             · simp [rExt] at hv
  rw [show graphOpenRegionNetwork a (rExt R) (regionGluingBoundary _ _ _ (eμ.symm μ) θP)
        (fun v => σP ⟨v.val, Finset.mem_union_left _ v.property⟩) = openRegionCutMap A R σ μ by
      rw [hσ R Finset.subset_union_left σ (fun x hx => by simp [assembleRegionσ, hx]),
        openRegionCutMap_eq_twisted_network A R t hu_R]
      refine congrArg (openRegionCutMap A R σ) (funext fun i => ?_)
      have hj := (squareExtendedGraph_joining_iff hR ((eR R).symm i).val).mpr
          ((eR R).symm i).property
      simp only [regionGluingBoundary, regionGluingLabels, hj, eμ, eJoin, Equiv.arrowCongr,
        Equiv.coe_fn_symm_mk, Equiv.trans_apply, Equiv.subtypeEquivRight_apply, Equiv.refl_symm,
        Equiv.refl_apply, Function.comp_apply]
      exact congrArg μ (Equiv.apply_symm_apply (eR R) i),
    show graphOpenRegionNetwork a (sExt R) (regionGluingBoundary _ _ _ (eμ.symm μ) θP)
        (fun v => σP ⟨v.val, Finset.mem_union_right _ v.property⟩) =
      regularTwistedOpenRegionMatrix (squareExtendedSite A) (squareExtendedEdgeLabels t) (sExt R)
        (eS R) (regionInlEquiv _ τ) (sextJoinPair hR μ θ) by
      rw [hσ (Finset.univ \ R) Finset.subset_union_right τ
          (fun x hx => by simp [assembleRegionσ, (Finset.mem_sdiff.mp hx).2]),
        regularTwistedOpenRegionMatrix, regularOpenRegionMatrix_apply_eq_network]
      refine congrArg (fun ν => graphOpenRegionNetwork a (sExt R) ν _) (funext fun f => ?_)
      simp only [sextJoinPair, Equiv.symm_apply_apply, regionGluingBoundary, regionGluingLabels]
      by_cases hRb : IsRegionBoundaryEdge (rExt R) f.val
      · rw [dite_eq_left ((squareExtendedGraph_joining_iff hR f.val).mpr hRb),
          show squareExtendedComplBoundaryEquiv hR f = .inl ⟨f.val, hRb⟩ by
            simp [squareExtendedComplBoundaryEquiv, hRb]]; simp [eμ, Equiv.arrowCongr]; rfl
      · rw [dite_eq_right (fun h => hRb ((squareExtendedGraph_joining_iff hR f.val).mp h))]
        obtain ⟨ℓ, he⟩ := (squareExtendedGraph_boundary_compl_cases R f.val f.property).resolve_left
            hRb
        have hfB : IsRegionBoundaryEdge (rExt R ∪ sExt R) f.val :=
          (squareExtendedGraph_union_compl R).symm ▸
            (he ▸ ((squareExtendedPhysBoundaryEquiv W H).symm ℓ).property)
        rw [dite_eq_left hfB, show squareExtendedComplBoundaryEquiv hR f = .inr ℓ by
          rw [show f = (squareExtendedComplBoundaryEquiv hR).symm (.inr ℓ) from Subtype.ext he,
            Equiv.apply_symm_apply]]
        exact congrArg θ (by rw [show (⟨f.val, hfB⟩ : BdyExt (rExt R ∪ sExt R)) = ePerim.symm ℓ from
          Subtype.ext he, Equiv.apply_symm_apply]),
    Equiv.apply_symm_apply]; ring
section CutWithIso
variable (hA : ∀ v, IsGIsometric (torusLegRep (leftRegularMatrix G)) (siteMap (A v)))
  (hR : IsSquareInteriorMargin R)
include hA hR
open scoped Classical in
private theorem openBoundary_cut_reduced_eq_smul (t : SquareBondLabels W H G)
    (Δ : SimpleGraph (SquareExtendedVertex W H)) (hΔ : Δ ≤ squareExtendedGraph W H)
    (hΔ_conn : (Δ.induce ((sExt R : Finset (SquareExtendedVertex W H)) : Set _)).Connected)
    (hu_Δ : ∀ f : ExtEdge W H, Δ.Adj f.val.1 f.val.2 → squareExtendedEdgeLabels t f = 1)
    (hu_R : ∀ f : ExtEdge W H, IsRegionIncidentEdge (rExt R) f → squareExtendedEdgeLabels t f = 1)
    (B : SquareOpenBoundaryConfig W H G → ℂ) (hB : squarePerimeterAverage B ≠ 0) :
    let C := regionPhysicalCutMatrix (squareOpenBoundaryState A t B) R
    let MR := openRegionCutMap A R
    ∃ α : ℂ, α ≠ 0 ∧ C * C.conjTranspose = α • (MR * MR.conjTranspose) := by
  let u := squareExtendedEdgeLabels t
  let eΘ := (squareOpenBoundaryEndpointEquiv W H).arrowCongr (Equiv.refl G)
  let Bleg : (SquarePerimeterLeg W H → G) → ℂ := fun θ => B (eΘ.symm θ)
  let Hu : Subgroup G :=
    { carrier := {x : G | ∀ f : ExtEdge W H, f.val.1 ∈ sExt R → f.val.2 ∈ sExt R →
        u f * x = x * u f}
      one_mem' := fun _ _ _ => by simp
      mul_mem' := fun hx hy f h1 h2 => by
        rw [← mul_assoc, hx f h1 h2, mul_assoc, hy f h1 h2, mul_assoc]
      inv_mem' := fun {x} hx f h1 h2 => by
        simpa [mul_assoc] using (congrArg (fun z => x⁻¹ * z * x⁻¹) (hx f h1 h2)).symm }
  obtain ⟨c, hc, hlocal⟩ := squareExtendedSite_exists_localGram A hA
  let γS := regularRegionGramScalar (Γ := squareExtendedGraph W H) (G := G)
    (fun v => (c v : ℂ)) (sExt R) / (Fintype.card G : ℂ)
  have hgramS : (regularTwistedOpenRegionMatrix (squareExtendedSite A) u (sExt R)
      (eS R)).conjTranspose * regularTwistedOpenRegionMatrix (squareExtendedSite A) u (sExt R)
      (eS R) = γS • regularBoundaryWeightedTranslation _
        (fun x => if x ∈ Hu then (1 : ℂ) else 0) :=
    (regularTwistedOpenRegionMatrix_crossGram_of_connected (squareExtendedSite A)
      (fun v => (c v : ℂ)) (sExt R) u u (eS R) (fun v η θ => hlocal ⟨v.val,
        squareExtendedGraph_union_compl R ▸ Finset.mem_union_right _ v.property⟩ η θ)
      hΔ hΔ_conn (fun f hf => ⟨hu_Δ f hf, hu_Δ f hf⟩) fun f hf => by
        suffices u f = 1 from ⟨this, this⟩
        rcases squareExtendedGraph_boundary_compl_cases R f hf with hRb | ⟨ℓ, rfl⟩
        · exact hu_R f (ManyBody.isRegionBoundaryEdge_touches _ hRb)
        · exact squareExtendedEdgeLabels_perimeter t ℓ).trans
      (congrArg (γS • ·) (congrArg (regularBoundaryWeightedTranslation _)
        (funext fun x => if_congr Iff.rfl rfl rfl)))
  refine ⟨γS * ∑ x : G, if x ∈ Hu then ∑ θ : SquarePerimeterLeg W H → G,
      star (Bleg (x • θ)) * Bleg θ else 0,
    mul_ne_zero (div_ne_zero (regularRegionGramScalar_ne_zero c hc (sExt R))
      (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
      (subgroup_average_sum_ne_zero Hu Bleg fun h0 => hB <| funext fun θ => by
        have hsm (g : G) : eΘ.symm (g • eΘ θ) = g • θ :=
          funext fun p => by simp [eΘ, Equiv.arrowCongr]
        simpa only [squarePerimeterAverage, Bleg, Pi.zero_apply, hsm] using
          congrFun h0 (eΘ θ)), ?_⟩
  rw [openBoundary_cut_factorization A R hR t hu_R B,
    show openCompMat A t R hR B = Matrix.of fun τ μ => ∑ θ : SquarePerimeterLeg W H → G,
      Bleg θ * regularTwistedOpenRegionMatrix (squareExtendedSite A) u (sExt R) (eS R)
        (regionInlEquiv (d := d) (Finset.univ \ R) τ) (sextJoinPair hR μ θ) by ext τ μ; rfl]
  exact weighted_cut_gram_eq_smul (openRegionCutMap A R)
    (regularTwistedOpenRegionMatrix (squareExtendedSite A) u (sExt R) (eS R))
    (regionInlEquiv (d := d) (Finset.univ \ R)) Bleg (sextJoinPair hR) γS Hu hgramS
    (sextJoinPair_eq_smul_iff hR) fun x σ μ => by
      simp only [openRegionCutMap, Matrix.submatrix_apply, id_eq]
      exact regularOpenRegionMatrix_translation (squareExtendedSite A)
        (squareExtendedSite_translation A hA) (rExt R) (eR R) x (regionInlEquiv R σ) μ
private theorem openBoundary_avoiding_canonical
    (hS : ((squareLatticeGraph (W + 1) (H + 1)).induce
      ((Finset.univ \ R : Finset (SqVert W H)) : Set _)).Connected)
    (g : G) {a b : SquarePlaquette W H} (p : SquareDualPath a b)
    (hp : ∀ q ∈ (squareDualPathGraphWalk p).support, q ∉ squareIncidentDualPlaquettes R)
    (B : SquareOpenBoundaryConfig W H G → ℂ) (hB : squarePerimeterAverage B ≠ 0) :
    let MR := openRegionCutMap A R
    let C := regionPhysicalCutMatrix (squareOpenBoundaryState A (squareDualFluxLabels g p) B) R
    let C₀ := regionPhysicalCutMatrix (squareOpenBoundaryState A 1 B) R
    C ≠ 0 ∧ C₀ ≠ 0 ∧
      (C * C.conjTranspose).trace⁻¹ • (C * C.conjTranspose) =
        (MR * MR.conjTranspose).trace⁻¹ • (MR * MR.conjTranspose) ∧
      (C₀ * C₀.conjTranspose).trace⁻¹ • (C₀ * C₀.conjTranspose) =
        (MR * MR.conjTranspose).trace⁻¹ • (MR * MR.conjTranspose) := by
  obtain ⟨q, hq_path, hq_avoids⟩ := exists_squareDualPath_simple_of_avoids p hp
  obtain ⟨α₀, hα₀, hvac⟩ := openBoundary_cut_reduced_eq_smul A R hA hR 1 (squareExtendedGraph W H)
    le_rfl (squareExtendedGraph_connected_image_inl (fun _ _ h => h) hS)
    (fun _ _ => by simp) (fun _ _ => by simp) B hB
  obtain ⟨α, hα, hflux⟩ := openBoundary_cut_reduced_eq_smul A R hA hR (squareDualFluxLabels g q)
    (squareExtendedUncrossedGraph q) (squareExtendedUncrossedGraph_le q)
    (squareExtendedGraph_connected_image_inl (Δ := squareExtendedUncrossedGraph q) (fun _ _ h => h)
      (connected_squareDualUncrossedGraph_compl hS q hq_path hq_avoids))
    (fun f hf => by
      obtain ⟨e | ℓ, rfl⟩ := (squareExtendedEdgeEquiv W H).symm.surjective f
      · exact squareGraphEdgeLabels_eq_one_of_not_mem_crossedEdges g q e
          (ManyBody.Edge.ofAdj_eq_of_endpoints hf.1 e (Or.inl ⟨rfl, rfl⟩) ▸ hf.2)
      · exact hf.elim)
    (fun f hf => by
      obtain ⟨e | ℓ, rfl⟩ := (squareExtendedEdgeEquiv W H).symm.surjective f
      · exact squareGraphEdgeLabels_eq_one_of_not_mem_crossedEdges g q e
          (not_mem_squareDualPathCrossedEdges_of_incident_of_avoids q hq_avoids
            (by simpa [rExt, IsRegionIncidentEdge, squareExtendedEdgeEquiv,
              squareExtendedInternalEdge] using hf))
      · exact squareExtendedEdgeLabels_perimeter _ ℓ) B hB
  let MR := openRegionCutMap A R
  have hC₀ : regionPhysicalCutMatrix (squareOpenBoundaryState A 1 B) R ≠ 0 :=
    (regionPhysicalCutMatrix_ne_zero_iff _ R).mpr
      ((squareOpenBoundaryState_vacuum_ne_zero_iff A hA B).mpr hB)
  have hMR : MR * MR.conjTranspose ≠ 0 := fun h0 =>
    hC₀ (Matrix.self_mul_conjTranspose_eq_zero.mp (by rw [hvac, h0, smul_zero]))
  have hnorm {M : Matrix (RegionPhysicalConfig (d := d) R)
      (RegionPhysicalConfig (d := d) (Finset.univ \ R)) ℂ} {c : ℂ} (hc : c ≠ 0)
      (h : M * M.conjTranspose = c • (MR * MR.conjTranspose)) : M ≠ 0 ∧
      (M * M.conjTranspose).trace⁻¹ • (M * M.conjTranspose) =
        (MR * MR.conjTranspose).trace⁻¹ • (MR * MR.conjTranspose) :=
    ⟨fun h0 => hMR ((smul_eq_zero.mp (by rw [← h, h0, Matrix.zero_mul])).resolve_left hc), by
      rw [h, Matrix.trace_smul, smul_eq_mul, mul_inv_rev, smul_smul, mul_assoc,
        inv_mul_cancel₀ hc, mul_one]⟩
  dsimp only; rw [← openBoundaryState_deform A hA g p q B]
  exact ⟨(hnorm hα hflux).1, hC₀, (hnorm hα hflux).2, (hnorm hα₀ hvac).2⟩
end CutWithIso
end CutInternal
section PublicOpenBoundary
variable (A : SquareLatticeVertex (W + 1) (H + 1) → G → G → G → G → Fin d → ℂ)
  (hA : ∀ v, IsGIsometric (torusLegRep (leftRegularMatrix G)) (siteMap (A v)))
include hA

/-- **Open-boundary avoiding-path vacuum reduced density (arbitrary boundary `B`):** for any
avoiding dual path `p` and `B` with `squarePerimeterAverage B ≠ 0`, both cuts equal vacuum.
Source: SCP10, arXiv:1001.3807v3, Lemma 6.14, lines 2166–2214. -/
theorem squareOpenBoundary_avoidingFlux_normalized_density_eq_vacuum
    (R : Finset (SquareLatticeVertex (W + 1) (H + 1))) (hR_margin : IsSquareInteriorMargin R)
    (hS : ((squareLatticeGraph (W + 1) (H + 1)).induce
      ((Finset.univ \ R : Finset (SquareLatticeVertex (W + 1) (H + 1))) : Set _)).Connected)
    (g : G) {a b : SquarePlaquette W H} (p : SquareDualPath a b)
    (hp : ∀ q ∈ (squareDualPathGraphWalk p).support, q ∉ squareIncidentDualPlaquettes R)
    (B : SquareOpenBoundaryConfig W H G → ℂ) (hB : squarePerimeterAverage B ≠ 0) :
    let M := regionPhysicalCutMatrix (squareOpenBoundaryState A (squareDualFluxLabels g p) B) R
    let M₀ := regionPhysicalCutMatrix (squareOpenBoundaryState A 1 B) R
    M ≠ 0 ∧ M₀ ≠ 0 ∧ (M * M.conjTranspose).trace⁻¹ • (M * M.conjTranspose) =
      (M₀ * M₀.conjTranspose).trace⁻¹ • (M₀ * M₀.conjTranspose) := by
  obtain ⟨hM, hM₀, h1, h2⟩ := openBoundary_avoiding_canonical A R hA hR_margin hS g p hp B hB
  exact ⟨hM, hM₀, h1.trans h2.symm⟩

/-- **Open-boundary vacuum reduced density from simple connectedness (arbitrary boundary `B`):**
for any bulk region `R` with simply connected primal and four-corner dual realizations excluding
`a, b` and `B` with `squarePerimeterAverage B ≠ 0`, both cuts equal vacuum. Source: SCP10,
Lemma 6.14, lines 2166–2214. -/
theorem squareOpenBoundary_flux_normalized_density_eq_vacuum_of_isSimplyConnected
    (R : Finset (SquareLatticeVertex (W + 1) (H + 1))) (hR_bulk : IsSquareBulkRegion R)
    (hSC : IsSimplyConnected (squareRegionRealization R))
    (hBSC : IsSimplyConnected (squareRegionRealization (squareIncidentDualPlaquettes R)))
    (g : G) {a b : SquarePlaquette W H} (p : SquareDualPath a b)
    (ha : a ∉ squareIncidentDualPlaquettes R) (hb : b ∉ squareIncidentDualPlaquettes R)
    (B : SquareOpenBoundaryConfig W H G → ℂ) (hB : squarePerimeterAverage B ≠ 0) :
    let M := regionPhysicalCutMatrix (squareOpenBoundaryState A (squareDualFluxLabels g p) B) R
    let M₀ := regionPhysicalCutMatrix (squareOpenBoundaryState A 1 B) R
    M ≠ 0 ∧ M₀ ≠ 0 ∧ (M * M.conjTranspose).trace⁻¹ • (M * M.conjTranspose) =
      (M₀ * M₀.conjTranspose).trace⁻¹ • (M₀ * M₀.conjTranspose) := by
  have hRm := isSquareInteriorMargin_of_isSquareBulkRegion hR_bulk
  obtain ⟨q, _, hq⟩ := exists_squareDualPath_avoiding_of_isSimplyConnected
    (squareIncidentDualPlaquettes R) (isSquareInteriorMargin_squareIncidentDualPlaquettes hR_bulk)
    hBSC ha hb
  dsimp only; rw [← openBoundaryState_deform A hA g p q B]
  exact squareOpenBoundary_avoidingFlux_normalized_density_eq_vacuum A hA R hRm
    (squareLatticeGraph_compl_connected_of_isSimplyConnected R hRm hSC) g q hq B hB

/-- **Boundary independence of bulk reduced density:** any two perimeter tensors `B₁, B₂` with
nonzero group averages induce the same normalized reduced density on `R`.
Source: SCP10, lines 2166–2214. -/
theorem squareOpenBoundary_flux_normalized_density_independent_of_boundary
    (R : Finset (SquareLatticeVertex (W + 1) (H + 1))) (hR_bulk : IsSquareBulkRegion R)
    (hSC : IsSimplyConnected (squareRegionRealization R))
    (hBSC : IsSimplyConnected (squareRegionRealization (squareIncidentDualPlaquettes R)))
    (g : G) {a b : SquarePlaquette W H} (p : SquareDualPath a b)
    (ha : a ∉ squareIncidentDualPlaquettes R) (hb : b ∉ squareIncidentDualPlaquettes R)
    (B₁ B₂ : SquareOpenBoundaryConfig W H G → ℂ)
    (hB₁ : squarePerimeterAverage B₁ ≠ 0) (hB₂ : squarePerimeterAverage B₂ ≠ 0) :
    let M₁ := regionPhysicalCutMatrix (squareOpenBoundaryState A (squareDualFluxLabels g p) B₁) R
    let M₂ := regionPhysicalCutMatrix (squareOpenBoundaryState A (squareDualFluxLabels g p) B₂) R
    M₁ ≠ 0 ∧ M₂ ≠ 0 ∧ (M₁ * M₁.conjTranspose).trace⁻¹ • (M₁ * M₁.conjTranspose) =
      (M₂ * M₂.conjTranspose).trace⁻¹ • (M₂ * M₂.conjTranspose) := by
  have hRm := isSquareInteriorMargin_of_isSquareBulkRegion hR_bulk
  have hS := squareLatticeGraph_compl_connected_of_isSimplyConnected R hRm hSC
  obtain ⟨q, _, hq⟩ := exists_squareDualPath_avoiding_of_isSimplyConnected
    (squareIncidentDualPlaquettes R) (isSquareInteriorMargin_squareIncidentDualPlaquettes hR_bulk)
    hBSC ha hb
  obtain ⟨hM₁, _, hd₁, _⟩ := openBoundary_avoiding_canonical A R hA hRm hS g q hq B₁ hB₁
  obtain ⟨hM₂, _, hd₂, _⟩ := openBoundary_avoiding_canonical A R hA hRm hS g q hq B₂ hB₂
  dsimp only; rw [← openBoundaryState_deform A hA g p q B₁,
    ← openBoundaryState_deform A hA g p q B₂]; exact ⟨hM₁, hM₂, hd₁.trans hd₂.symm⟩

/-- **Subregion marginal extension:** every subregion `R ⊆ S` of an admissible bulk simply
connected envelope `S` has the vacuum normalized reduced density. Source: SCP10, Lemma 6.14. -/
theorem squareOpenBoundary_flux_normalized_density_eq_vacuum_of_subset_isSimplyConnected
    (R S : Finset (SquareLatticeVertex (W + 1) (H + 1))) (hRS : R ⊆ S)
    (hS_bulk : IsSquareBulkRegion S) (hSC : IsSimplyConnected (squareRegionRealization S))
    (hBSC : IsSimplyConnected (squareRegionRealization (squareIncidentDualPlaquettes S)))
    (g : G) {a b : SquarePlaquette W H} (p : SquareDualPath a b)
    (ha : a ∉ squareIncidentDualPlaquettes S) (hb : b ∉ squareIncidentDualPlaquettes S)
    (B : SquareOpenBoundaryConfig W H G → ℂ) (hB : squarePerimeterAverage B ≠ 0) :
    let M := regionPhysicalCutMatrix (squareOpenBoundaryState A (squareDualFluxLabels g p) B) R
    let M₀ := regionPhysicalCutMatrix (squareOpenBoundaryState A 1 B) R
    M ≠ 0 ∧ M₀ ≠ 0 ∧ (M * M.conjTranspose).trace⁻¹ • (M * M.conjTranspose) =
      (M₀ * M₀.conjTranspose).trace⁻¹ • (M₀ * M₀.conjTranspose) := by
  obtain ⟨hM, hM₀, hdens⟩ :=
    squareOpenBoundary_flux_normalized_density_eq_vacuum_of_isSimplyConnected
      A hA S hS_bulk hSC hBSC g p ha hb B hB
  exact ⟨(regionPhysicalCutMatrix_ne_zero_iff _ R).mpr
      ((regionPhysicalCutMatrix_ne_zero_iff _ S).mp hM),
    (regionPhysicalCutMatrix_ne_zero_iff _ R).mpr
      ((regionPhysicalCutMatrix_ne_zero_iff _ S).mp hM₀),
    regionPhysicalCutMatrix_normalized_reduced_eq_of_subset _ _ hRS hdens⟩

end PublicOpenBoundary
omit [DecidableEq G] in
/-- **Unconditional closed-graph open-square vacuum reduced density:** on `squareLatticeGraph`,
any connected bulk region `R` whose primal and four-corner dual realizations are simply connected
and exclude `p₀, p₁` has the vacuum normalized reduced density. Source: SCP10, Lemma 6.14. -/
theorem squareFlux_normalized_density_eq_vacuum_of_isSimplyConnected
    (a : (v : SquareLatticeVertex (W + 1) (H + 1)) →
      (IncidentEdge (squareLatticeGraph (W + 1) (H + 1)) v → G) → Fin d → ℂ)
    (ha : ∀ v, IsGIsometric
      (regularLegRepresentation (IncidentEdge (squareLatticeGraph (W + 1) (H + 1)) v))
      (regularSiteMap (a v)))
    (R : Finset (SquareLatticeVertex (W + 1) (H + 1)))
    (hR : ((squareLatticeGraph (W + 1) (H + 1)).induce
      (R : Set (SquareLatticeVertex (W + 1) (H + 1)))).Connected)
    (hR_bulk : IsSquareBulkRegion R) (hSC : IsSimplyConnected (squareRegionRealization R))
    (hBSC : IsSimplyConnected (squareRegionRealization (squareIncidentDualPlaquettes R)))
    (g : G) {p₀ p₁ : SquarePlaquette W H} (p : SquareDualPath p₀ p₁)
    (hp₀ : p₀ ∉ squareIncidentDualPlaquettes R) (hp₁ : p₁ ∉ squareIncidentDualPlaquettes R) :
    let M := regularPhysicalCutMatrix
      (regularTwistedSite a (squareGraphEdgeLabels (squareDualFluxLabels g p))) R
    let M₀ := regularPhysicalCutMatrix a R
    M ≠ 0 ∧ M₀ ≠ 0 ∧ (M * M.conjTranspose).trace⁻¹ • (M * M.conjTranspose) =
      (M₀ * M₀.conjTranspose).trace⁻¹ • (M₀ * M₀.conjTranspose) := by
  classical
  have hS := squareLatticeGraph_compl_connected_of_isSimplyConnected R
    (isSquareInteriorMargin_of_isSquareBulkRegion hR_bulk) hSC
  obtain ⟨q, hq_path, hq_avoids⟩ := exists_squareDualPath_avoiding_of_isSimplyConnected
    (squareIncidentDualPlaquettes R) (isSquareInteriorMargin_squareIncidentDualPlaquettes hR_bulk)
    hBSC hp₀ hp₁
  have hU_conn := connected_squareDualUncrossedGraph_compl hS q hq_path hq_avoids
  obtain ⟨o⟩ := hU_conn.nonempty; obtain ⟨r⟩ := hR.nonempty; obtain ⟨s⟩ := hS.nonempty
  dsimp only; rw [show regularPhysicalCutMatrix
      (regularTwistedSite a (squareGraphEdgeLabels (squareDualFluxLabels g p))) R =
      regularPhysicalCutMatrix
        (regularTwistedSite a (squareGraphEdgeLabels (squareDualFluxLabels g q))) R from
    Matrix.ext fun σ τ => sameState_squareDualFlux a
      (fun v _ x η s => (ha v).toIsGInjective.regularSiteMap_translation x η s) g p q
      (assembleRegionσ R σ τ)]
  exact squareAvoidingFlux_normalized_density_eq_vacuum a ha g q R hR hS
    (nonempty_regionBoundaryEdge_of_connected
      (connected_squareLatticeGraph (Nat.succ_pos W) (Nat.succ_pos H)) ⟨r.val, r.property⟩
      fun heq => (Finset.mem_sdiff.mp s.property).2 (heq.symm ▸ Finset.mem_univ s.val))
    ((squareDualUncrossedGraph q).induce ((Finset.univ \ R : Finset (SqVert W H)) : Set _))
    (fun _ _ h => squareDualUncrossedGraph_le q h) o (fun {v w} h => by
      have h1 := squareGraphEdgeLabels_eq_one_of_not_mem_crossedEdges g q
        (ManyBody.Edge.ofAdj h.1) h.2
      unfold regularDirectedTransport; split_ifs; exacts [h1, by rw [inv_eq_one]; exact h1])
    (fun v _ => hU_conn.preconnected o v)
    (fun e he => squareGraphEdgeLabels_eq_one_of_not_mem_crossedEdges g q e
      (not_mem_squareDualPathCrossedEdges_of_incident_of_avoids q hq_avoids he))
end OpenBoundaryDensity
end TNLean.PEPS
