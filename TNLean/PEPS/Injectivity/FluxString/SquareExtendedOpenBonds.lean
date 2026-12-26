/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Graph.DualHomotopy.SquareDualHomotopyAvoidance
public import TNLean.PEPS.Injectivity.FluxString.SquareOpenFluxDetection

/-!
# The bonds of an open square and the edges of the extended square graph

The bonds of an open `(W + 1) × (H + 1)` square, those that leave its perimeter included, are the
edges of the extended square graph, which has one more vertex for every leg of the perimeter
(`squareOpenBondEquiv`). The incident bonds of a site correspond
(`squareExtendedToOpenIncidentEquiv`), so four-leg tensors and bond labels extend to that graph
(`squareExtendedSite`, `squareExtendedEdgeLabels`).

Source: SCP10, arXiv:1001.3807v3, Definition 6.13, Lemma 6.14, lines 2166–2214.
-/

@[expose] public section

noncomputable section
open ManyBody (Edge SquareLatticeVertex squareLatticeGraph squareLatticeRightEdge
  squareLatticeUpEdge IsHorizontalSquareLatticeEdge IsVerticalSquareLatticeEdge
  horizontalSquareLatticeEdge_coords verticalSquareLatticeEdge_coords
  squareLatticeEdge_horizontal_or_vertical)
open TNLean.PEPS.DependentBondNetwork TNLean.Network.DependentBondNetwork

namespace TNLean.PEPS

/-- The vertices of the square lattice with `W × H` plaquettes. -/
abbrev SqVert (W H : ℕ) := SquareLatticeVertex (W + 1) (H + 1)

variable {W H d : ℕ} {G : Type*}

/-- The outer end of a leg of the perimeter, as an end of a boundary bond. -/
def perimOpenEndpoint : SquarePerimeterLeg W H → SquareOpenBond W H × Bool
  | .left y => (.leftBdy y, true) | .right y => (.rightBdy y, false)
  | .top x => (.topBdy x, true)   | .bottom x => (.bottomBdy x, false)

open scoped Classical in
/-- Bijection between `SquareOpenBond W H` and edges of `squareExtendedGraph W H`. -/
def squareOpenBondEquiv (W H : ℕ) : SquareOpenBond W H ≃ Edge (squareExtendedGraph W H) where
  toFun
    | .horiz b => squareExtendedInternalEdge (squareLatticeRightEdge b.1.val b.2.val (by omega)
        b.2.isLt)
    | .vert b => squareExtendedInternalEdge (squareLatticeUpEdge b.1.val b.2.val b.1.isLt
        (by omega))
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

theorem squareOpenBondEquiv_mem_inl_iff (b : SquareOpenBond W H) (v : SqVert W H) :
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

end TNLean.PEPS
