/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.FundamentalTheorem.Normal.CoarseThreeSite.SingleEdgeTransfer

/-!
# The coherent coarse blocking frame of a one-edge blocking datum

The coarse three-site route of
`TNLean.PEPS.FundamentalTheorem.Normal.CoarseThreeSite.SingleEdgeTransfer` delivers the per-edge
gauge through the interface `TNLean.PEPS.exists_regionEdgeGauge_of_coherentFrames`, whose input is a
`CoherentCoarseBlockingFrame` at each tensor sharing the three regions, the bond
dimensions, and the single distinguished crossing edge.

This file builds the frame from a one-edge blocking datum
(`TNLean.PEPS.NormalEdgeBlockingData`) over the concrete region-injectivity
predicate of a tensor (`regionInjectivityDataOf A`).  The three regions and their
blocked-tensor injectivities come directly from the datum; the partition geometry
(pairwise disjointness and coverage) comes from the datum's disjointness and cover
fields.  The coarse super-bonds carry the original inter-region crossing
configurations through the canonical fintype enumeration, and each super-site's leg
identification is assembled from the two bond models on its incident super-edges
through the boundary-edge partition of its region (every boundary edge of a region
crosses to exactly one partner region).  With the leg identifications built this way
the six factoring fields hold definitionally.

The single-crossing hypothesis `IsCrossingEdge A red blue g ↔ g = e` is the
coordinate computation supplied separately by the lattice geometry; here it is a
plain hypothesis.

## References

- [Molnár, Garre-Rubio, Pérez-García, Schuch, Cirac, *Normal projected entangled
  pair states generating the same state*, arXiv:1804.04964, Section 3, proof of
  Theorem 3, lines 1449--1500 of `Papers/1804.04964/paper_normal.tex` (the three
  injective regions around an edge partition the lattice)](https://arxiv.org/abs/1804.04964)
-/

@[expose] public section

open ManyBody (Edge)

open scoped BigOperators Matrix

namespace TNLean
namespace PEPS

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
variable {A : Tensor G d}

/-! ### Enumeration of the incident super-edges

Each coarse super-site has exactly two incident super-edges
(`TNLean.PEPS.FundamentalTheorem.Normal.CoarseThreeSite.CoherentFrame`).  The case lemmas below name
them and support the leg-pair equivalences that split a per-super-site leg assignment into
its two incident super-bond values. -/

/-- An incident super-edge of the red super-site is `r-b` or `r-c`. -/
theorem incident0_cases (ie : IncidentEdge coarseGraph 0) :
    ie = incidentRB0 ∨ ie = incidentRC0 := by
  obtain ⟨e, he⟩ := ie
  rcases coarse_edge_cases e with h | h | h <;> subst h
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact absurd (show False by rcases he with h | h <;> simp [coarseEdgeBC] at h) id

/-- An incident super-edge of the blue super-site is `r-b` or `b-c`. -/
theorem incident1_cases (ie : IncidentEdge coarseGraph 1) :
    ie = incidentRB1 ∨ ie = incidentBC1 := by
  obtain ⟨e, he⟩ := ie
  rcases coarse_edge_cases e with h | h | h <;> subst h
  · exact Or.inl rfl
  · exact absurd (show False by rcases he with h | h <;> simp [coarseEdgeRC] at h) id
  · exact Or.inr rfl

/-- An incident super-edge of the complement super-site is `r-c` or `b-c`. -/
theorem incident2_cases (ie : IncidentEdge coarseGraph 2) :
    ie = incidentRC2 ∨ ie = incidentBC2 := by
  obtain ⟨e, he⟩ := ie
  rcases coarse_edge_cases e with h | h | h <;> subst h
  · exact absurd (show False by rcases he with h | h <;> simp [coarseEdgeRB] at h) id
  · exact Or.inl rfl
  · exact Or.inr rfl

/-! ### Splitting an assignment into two parts

A leg assignment of a super-site is a pair of values on its two incident
super-edges, and the boundary configuration of a region is a pair of crossing
configurations with the two other regions. -/

/-- An assignment on a type with two elements is the pair of its values. -/
def pairValuesEquiv {ι : Type*} [DecidableEq ι] {β : ι → Type*} {i j : ι}
    (hne : j ≠ i) (h : ∀ k, k = i ∨ k = j) : (∀ k, β k) ≃ β i × β j where
  toFun f := (f i, f j)
  invFun p k := if hk : k = i then hk ▸ p.1 else (h k).resolve_left hk ▸ p.2
  left_inv f := by
    funext k
    rcases h k with rfl | rfl <;> simp [hne]
  right_inv p := by
    simp [hne]

variable {red blue complement : Finset V}

/-- If every boundary edge of `R` lies in exactly one of two classes of boundary edges, then a
boundary configuration of `R` is the pair of its restrictions to the two classes. -/
noncomputable def boundarySplitEquiv {R : Finset V} {p q : Edge G → Prop}
    (hp : ∀ g, p g → ManyBody.IsRegionBoundaryEdge (G := G) R g)
    (hq : ∀ g, q g → ManyBody.IsRegionBoundaryEdge (G := G) R g)
    (hor : ∀ g, ManyBody.IsRegionBoundaryEdge (G := G) R g → p g ∨ q g)
    (hnot : ∀ g, p g → ¬ q g) :
    RegionBoundaryConfig (G := G) A R ≃
      ((g : {g // p g}) → Fin (A.bondDim g.val)) × ((g : {g // q g}) → Fin (A.bondDim g.val)) :=
  open scoped Classical in
  { toFun μ := (fun g ↦ μ ⟨g.val, hp _ g.property⟩, fun g ↦ μ ⟨g.val, hq _ g.property⟩)
    invFun P b := if hb : p b.val then P.1 ⟨b.val, hb⟩
      else P.2 ⟨b.val, (hor _ b.property).resolve_left hb⟩
    left_inv μ := by
      funext b
      by_cases hb : p b.val <;> simp [hb]
    right_inv P := by
      refine Prod.ext (funext fun g ↦ dite_eq_left g.property)
        (funext fun g ↦ dite_eq_right fun hg ↦ hnot _ hg g.property) }

/-- The red boundary configuration splits into its `r-b` and `r-c` crossing
configurations. -/
noncomputable def redBoundaryEquivOf
    (hrb : Disjoint red blue) (hrc : Disjoint red complement)
    (hbc : Disjoint blue complement) (hcover : red ∪ blue ∪ complement = Finset.univ) :
    RegionBoundaryConfig (G := G) A red ≃
      (CrossingConfig (G := G) A red blue × CrossingConfig (G := G) A red complement) := by
  have hv : ∀ v, v ∈ red ∨ v ∈ blue ∨ v ∈ complement := by simpa [Finset.ext_iff] using hcover
  rw [Finset.disjoint_left] at hrb hrc hbc
  refine boundarySplitEquiv (fun g h ↦ h.1) (fun g h ↦ h.1) (fun g hg ↦ ?_)
    fun g h₁ h₂ ↦ ?_ <;> grind [IsCrossingEdge, ManyBody.IsRegionBoundaryEdge]

/-- The blue boundary configuration splits into its `r-b` and `b-c` crossing
configurations. -/
noncomputable def blueBoundaryEquivOf
    (hrb : Disjoint red blue) (hrc : Disjoint red complement)
    (hbc : Disjoint blue complement) (hcover : red ∪ blue ∪ complement = Finset.univ) :
    RegionBoundaryConfig (G := G) A blue ≃
      (CrossingConfig (G := G) A red blue × CrossingConfig (G := G) A blue complement) := by
  have hv : ∀ v, v ∈ red ∨ v ∈ blue ∨ v ∈ complement := by simpa [Finset.ext_iff] using hcover
  rw [Finset.disjoint_left] at hrb hrc hbc
  refine boundarySplitEquiv (fun g h ↦ h.2) (fun g h ↦ h.1) (fun g hg ↦ ?_)
    fun g h₁ h₂ ↦ ?_ <;> grind [IsCrossingEdge, ManyBody.IsRegionBoundaryEdge]

/-- The complement boundary configuration splits into its `r-c` and `b-c` crossing
configurations. -/
noncomputable def complementBoundaryEquivOf
    (hrb : Disjoint red blue) (hrc : Disjoint red complement)
    (hbc : Disjoint blue complement) (hcover : red ∪ blue ∪ complement = Finset.univ) :
    RegionBoundaryConfig (G := G) A complement ≃
      (CrossingConfig (G := G) A red complement × CrossingConfig (G := G) A blue complement) := by
  have hv : ∀ v, v ∈ red ∨ v ∈ blue ∨ v ∈ complement := by simpa [Finset.ext_iff] using hcover
  rw [Finset.disjoint_left] at hrb hrc hbc
  refine boundarySplitEquiv (fun g h ↦ h.2) (fun g h ↦ h.2) (fun g hg ↦ ?_)
    fun g h₁ h₂ ↦ ?_ <;> grind [IsCrossingEdge, ManyBody.IsRegionBoundaryEdge]

/-! ### The canonical coarse bond dimensions and bond models

The coarse super-bond of a super-edge carries the original inter-region crossing
configurations between the two incident regions.  The canonical choice takes the
coarse bond dimension to be the cardinality of that crossing-configuration type and
the bond model to be the canonical fintype enumeration.  Under positive bond
dimensions the crossing-configuration type is nonempty, so the coarse bond
dimensions are positive. -/

/-- The canonical coarse bond dimension on a super-edge: the cardinality of the
crossing configurations between the two incident regions, with the regions read off
the super-edge's two endpoints through `![red, blue, complement]`. -/
noncomputable def coarseBondDimOf (red blue complement : Finset V) :
    Edge coarseGraph → ℕ :=
  fun f => Fintype.card (CrossingConfig (G := G) A
    (![red, blue, complement] f.val.1) (![red, blue, complement] f.val.2))

/-- The canonical coarse bond dimensions are positive under positive bond
dimensions: a crossing configuration always exists (assign the zero index on every
crossing edge). -/
theorem coarseBondDimOf_pos (red blue complement : Finset V)
    (hpos : ∀ e : Edge G, 0 < A.bondDim e) (f : Edge coarseGraph) :
    0 < coarseBondDimOf (A := A) red blue complement f :=
  Fintype.card_pos_iff.mpr ⟨fun g => ⟨0, hpos g.val⟩⟩

/-- The canonical bond model on a super-edge: the fintype enumeration of the
crossing configurations between the two incident regions. -/
noncomputable def bondModelOf (red blue complement : Finset V) (f : Edge coarseGraph) :
    Fin (coarseBondDimOf (A := A) red blue complement f) ≃
      CrossingConfig (G := G) A
        (![red, blue, complement] f.val.1) (![red, blue, complement] f.val.2) :=
  (Fintype.equivFin _).symm

/-! ### The coarse blocking frame of a partition

The three regions, their blocked-tensor injectivities, the partition geometry, and
the canonical bond dimensions assemble a `CoarseBlockingFrame`.  Its leg
identifications are built from the two bond models on each super-site's incident
super-edges through the region-level boundary-edge split of the region. -/

/-- The coarse blocking frame of three partitioned, blocked-injective regions, with
the canonical bond dimensions and the leg identifications assembled from the bond
models through the boundary-edge split of each region.

Source: arXiv:1804.04964, Section 3, proof of Theorem 3, lines 1449--1500 of
`Papers/1804.04964/paper_normal.tex`. -/
noncomputable def coarseFrameOfRegions
    (hRed : RegionBlockedTensorInjective (G := G) A red)
    (hBlue : RegionBlockedTensorInjective (G := G) A blue)
    (hCompl : RegionBlockedTensorInjective (G := G) A complement)
    (hd : 0 < d) (hpos : ∀ e : Edge G, 0 < A.bondDim e)
    (hrb : Disjoint red blue) (hrc : Disjoint red complement) (hbc : Disjoint blue complement)
    (hcover : red ∪ blue ∪ complement = Finset.univ) :
    CoarseBlockingFrame (G := G) (d := d) A where
  red := red
  blue := blue
  complement := complement
  red_injective := hRed
  blue_injective := hBlue
  complement_injective := hCompl
  pos_dim := hd
  coarseBondDim := coarseBondDimOf red blue complement
  pos_coarseBondDim := fun f => coarseBondDimOf_pos red blue complement hpos f
  legEquivRed :=
    ((pairValuesEquiv (by decide) incident0_cases).trans
      ((bondModelOf red blue complement coarseEdgeRB).prodCongr
        (bondModelOf red blue complement coarseEdgeRC))).trans
      (redBoundaryEquivOf hrb hrc hbc hcover).symm
  legEquivBlue :=
    ((pairValuesEquiv (by decide) incident1_cases).trans
      ((bondModelOf red blue complement coarseEdgeRB).prodCongr
        (bondModelOf red blue complement coarseEdgeBC))).trans
      (blueBoundaryEquivOf hrb hrc hbc hcover).symm
  legEquivComplement :=
    ((pairValuesEquiv (by decide) incident2_cases).trans
      ((bondModelOf red blue complement coarseEdgeRC).prodCongr
        (bondModelOf red blue complement coarseEdgeBC))).trans
      (complementBoundaryEquivOf hrb hrc hbc hcover).symm

/-! ### The coherent coarse blocking frame

A coherent coarse blocking frame extends the coarse blocking frame above with the
per-super-edge bond models and the six factoring fields.  The bond models are the
canonical fintype enumerations supplied per super-edge by a case split; the
factoring fields then hold because each leg identification is, by construction, the
boundary split read through the bond model on the corresponding incident
super-edge. -/

/-- The canonical bond model of the coarse blocking frame, supplied per super-edge
by a case split on the three super-edges. -/
noncomputable def coherentBondModel
    (hRed : RegionBlockedTensorInjective (G := G) A red)
    (hBlue : RegionBlockedTensorInjective (G := G) A blue)
    (hCompl : RegionBlockedTensorInjective (G := G) A complement)
    (hd : 0 < d) (hpos : ∀ e : Edge G, 0 < A.bondDim e)
    (hrb : Disjoint red blue) (hrc : Disjoint red complement) (hbc : Disjoint blue complement)
    (hcover : red ∪ blue ∪ complement = Finset.univ) (f : Edge coarseGraph) :
    Fin ((coarseFrameOfRegions hRed hBlue hCompl hd hpos hrb hrc hbc hcover).coarseBondDim f) ≃
      CrossingConfig (G := G) A
        ((coarseFrameOfRegions hRed hBlue hCompl hd hpos hrb hrc hbc hcover).edgeRegions f).1
        ((coarseFrameOfRegions hRed hBlue hCompl hd hpos hrb hrc hbc hcover).edgeRegions f).2 :=
  if h : f = coarseEdgeRB then h ▸ bondModelOf red blue complement coarseEdgeRB
  else if h2 : f = coarseEdgeRC then h2 ▸ bondModelOf red blue complement coarseEdgeRC
  else if h3 : f = coarseEdgeBC then h3 ▸ bondModelOf red blue complement coarseEdgeBC
  else absurd ((coarse_edge_cases f).resolve_left h |>.resolve_left h2) h3

theorem coherentBondModel_rb
    (hRed : RegionBlockedTensorInjective (G := G) A red)
    (hBlue : RegionBlockedTensorInjective (G := G) A blue)
    (hCompl : RegionBlockedTensorInjective (G := G) A complement)
    (hd : 0 < d) (hpos : ∀ e : Edge G, 0 < A.bondDim e)
    (hrb : Disjoint red blue) (hrc : Disjoint red complement) (hbc : Disjoint blue complement)
    (hcover : red ∪ blue ∪ complement = Finset.univ) :
    coherentBondModel hRed hBlue hCompl hd hpos hrb hrc hbc hcover coarseEdgeRB =
      bondModelOf red blue complement coarseEdgeRB :=
  dite_eq_left rfl

theorem coherentBondModel_rc
    (hRed : RegionBlockedTensorInjective (G := G) A red)
    (hBlue : RegionBlockedTensorInjective (G := G) A blue)
    (hCompl : RegionBlockedTensorInjective (G := G) A complement)
    (hd : 0 < d) (hpos : ∀ e : Edge G, 0 < A.bondDim e)
    (hrb : Disjoint red blue) (hrc : Disjoint red complement) (hbc : Disjoint blue complement)
    (hcover : red ∪ blue ∪ complement = Finset.univ) :
    coherentBondModel hRed hBlue hCompl hd hpos hrb hrc hbc hcover coarseEdgeRC =
      bondModelOf red blue complement coarseEdgeRC :=
  (dite_eq_right (by decide)).trans (dite_eq_left rfl)

theorem coherentBondModel_bc
    (hRed : RegionBlockedTensorInjective (G := G) A red)
    (hBlue : RegionBlockedTensorInjective (G := G) A blue)
    (hCompl : RegionBlockedTensorInjective (G := G) A complement)
    (hd : 0 < d) (hpos : ∀ e : Edge G, 0 < A.bondDim e)
    (hrb : Disjoint red blue) (hrc : Disjoint red complement) (hbc : Disjoint blue complement)
    (hcover : red ∪ blue ∪ complement = Finset.univ) :
    coherentBondModel hRed hBlue hCompl hd hpos hrb hrc hbc hcover coarseEdgeBC =
      bondModelOf red blue complement coarseEdgeBC :=
  (dite_eq_right (by decide)).trans ((dite_eq_right (by decide)).trans (dite_eq_left rfl))

/-- **The coherent coarse blocking frame of three partitioned, blocked-injective
regions.**

The underlying coarse blocking frame is `coarseFrameOfRegions`; the bond models are
the canonical per-super-edge enumerations `coherentBondModel`.  Each factoring field
holds because the leg identification reads each boundary edge through the bond model
on its incident super-edge.

This is the frame used by the per-edge gauge interface
`exists_regionEdgeGauge_of_coherentFrames`.  No single-vertex injectivity of the
original tensor is used: the only injectivity inputs are the three blocked-region
injectivities `hRed`, `hBlue`, `hCompl`.

Source: arXiv:1804.04964, Section 3, proof of Theorem 3, lines 1449--1500 of
`Papers/1804.04964/paper_normal.tex`. -/
noncomputable def coherentFrameOfRegions
    (hRed : RegionBlockedTensorInjective (G := G) A red)
    (hBlue : RegionBlockedTensorInjective (G := G) A blue)
    (hCompl : RegionBlockedTensorInjective (G := G) A complement)
    (hd : 0 < d) (hpos : ∀ e : Edge G, 0 < A.bondDim e)
    (hrb : Disjoint red blue) (hrc : Disjoint red complement) (hbc : Disjoint blue complement)
    (hcover : red ∪ blue ∪ complement = Finset.univ) :
    CoherentCoarseBlockingFrame (G := G) (d := d) A where
  toCoarseBlockingFrame := coarseFrameOfRegions hRed hBlue hCompl hd hpos hrb hrc hbc hcover
  bondModel := coherentBondModel hRed hBlue hCompl hd hpos hrb hrc hbc hcover
  factor_red legs b hf ie hie := by
    obtain rfl : ie = incidentRB0 := Subtype.ext hie
    rw [coherentBondModel_rb]
    exact dite_eq_left hf
  factor_red_rc legs b hf ie hie := by
    obtain rfl : ie = incidentRC0 := Subtype.ext hie
    rw [coherentBondModel_rc]
    exact dite_eq_right fun h ↦ by
      rw [Finset.disjoint_left] at hrb hrc hbc
      grind [IsCrossingEdge, ManyBody.IsRegionBoundaryEdge, coarseFrameOfRegions]
  factor_blue_rb legs b hf ie hie := by
    obtain rfl : ie = incidentRB1 := Subtype.ext hie
    rw [coherentBondModel_rb]
    exact dite_eq_left hf
  factor_blue_bc legs b hf ie hie := by
    obtain rfl : ie = incidentBC1 := Subtype.ext hie
    rw [coherentBondModel_bc]
    exact dite_eq_right fun h ↦ by
      rw [Finset.disjoint_left] at hrb hrc hbc
      grind [IsCrossingEdge, ManyBody.IsRegionBoundaryEdge, coarseFrameOfRegions]
  factor_compl_rc legs b hf ie hie := by
    obtain rfl : ie = incidentRC2 := Subtype.ext hie
    rw [coherentBondModel_rc]
    exact dite_eq_left hf
  factor_compl_bc legs b hf ie hie := by
    obtain rfl : ie = incidentBC2 := Subtype.ext hie
    rw [coherentBondModel_bc]
    exact dite_eq_right fun h ↦ by
      rw [Finset.disjoint_left] at hrb hrc hbc
      grind [IsCrossingEdge, ManyBody.IsRegionBoundaryEdge, coarseFrameOfRegions]

end PEPS
end TNLean
