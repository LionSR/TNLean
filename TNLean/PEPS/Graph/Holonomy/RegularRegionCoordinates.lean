/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Graph.Region.RegionBonds
public import TNLean.PEPS.Graph.Region.InjectiveRegion
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Tactic.Group
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Subtype

/-!
# Spanning-tree coordinates for regular physical half-edge labels

The reversible changes of regular-group coordinates in SCP10,
arXiv:1001.3807, lines 1765–1920, extend along a spanning tree of a connected
region. Tree edge ratios determine a unique vertex labelling equal to the
identity at a chosen root. Removing this vertex labelling leaves boundary
coordinates, one reference coordinate on each internal edge, and one residual
coordinate on each edge outside the tree.

These are bijections of basis labels. No factorization of a contracted tensor,
region isometry, or entropy formula is assumed.

## References

- [arXiv:1001.3807](https://arxiv.org/abs/1001.3807) -- N. Schuch, J. I. Cirac,
  D. Pérez-García, *PEPS as ground states: degeneracy and topology*
-/

@[expose] public section

open ManyBody (Edge)

namespace TNLean.PEPS

variable {W G : Type*} [Fintype W] [LinearOrder W] [Group G] [Fintype G]

/-- Vertex labels normalized to the identity at a chosen root. -/
abbrev RootedGroupLabels (o : W) := {r : W → G // r o = 1}

/-- Omitting the fixed root coordinate identifies normalized labels with the
unconstrained labels on the remaining vertices. -/
noncomputable def rootedGroupLabelsEquiv (o : W) :
    ({v : W // v ≠ o} → G) ≃ RootedGroupLabels (G := G) o where
  toFun r := ⟨fun v => if h : v = o then 1 else r ⟨v, h⟩, by simp⟩
  invFun r v := r.val v.val
  left_inv r := by funext v; simp [v.property]
  right_inv r := by
    apply Subtype.ext
    funext v
    by_cases h : v = o
    · subst v; simp [r.property]
    · simp [h]

/-- The transport from the smaller to the larger endpoint of a tree edge. -/
def rootedTreeGradient (T : SimpleGraph W) (o : W)
    (r : RootedGroupLabels (G := G) o) : Edge T → G :=
  fun e => r.val e.val.2 * (r.val e.val.1)⁻¹

omit [Fintype W] [Fintype G] in
private theorem rootedTreeGradient_injective (T : SimpleGraph W) (hT : T.Connected)
    (o : W) : Function.Injective (rootedTreeGradient (G := G) T o) := by
  intro r s hrs
  have hAdj (u v : W) (h : T.Adj u v) :
      (r.val u)⁻¹ * s.val u = (r.val v)⁻¹ * s.val v := by
    have he := congrFun hrs (ManyBody.Edge.ofAdj h)
    change r.val (ManyBody.Edge.ofAdj h).val.2 * (r.val (ManyBody.Edge.ofAdj h).val.1)⁻¹ =
      s.val (ManyBody.Edge.ofAdj h).val.2 * (s.val (ManyBody.Edge.ofAdj h).val.1)⁻¹ at he
    have hc : (r.val (ManyBody.Edge.ofAdj h).val.1)⁻¹ * s.val (ManyBody.Edge.ofAdj h).val.1 =
        (r.val (ManyBody.Edge.ofAdj h).val.2)⁻¹ * s.val (ManyBody.Edge.ofAdj h).val.2 := by
      calc
        _ = (r.val (ManyBody.Edge.ofAdj h).val.2)⁻¹ *
            (r.val (ManyBody.Edge.ofAdj h).val.2 * (r.val (ManyBody.Edge.ofAdj h).val.1)⁻¹) *
            s.val (ManyBody.Edge.ofAdj h).val.1 := by group
        _ = _ := by rw [he]; group
    rcases ManyBody.Edge.ofAdj_endpoints h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · simpa [h₁, h₂] using hc
    · simpa [h₁, h₂] using hc.symm
  have hconst (v : W) : (r.val v)⁻¹ * s.val v = (r.val o)⁻¹ * s.val o := by
    obtain ⟨p⟩ := hT v o
    induction p with
    | nil => rfl
    | cons h _ ih => exact (hAdj _ _ h).trans (ih hrs hAdj)
  apply Subtype.ext
  funext v
  have hv := hconst v
  simp only [r.property, s.property, inv_one, one_mul] at hv
  exact inv_mul_eq_one.mp hv

/-- On a tree, arbitrary edge transports determine a unique normalized vertex
labelling. Injectivity follows along paths; the tree edge count gives
surjectivity for finite groups. Source: SCP10, lines 1765–1920. -/
noncomputable def rootedTreeGradientEquiv (T : SimpleGraph W) [DecidableRel T.Adj]
    (hT : T.IsTree) (o : W) : RootedGroupLabels (G := G) o ≃ (Edge T → G) :=
  Equiv.ofBijective (rootedTreeGradient T o) (by
    classical
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨rootedTreeGradient_injective T hT.connected o, ?_⟩
    rw [← Fintype.card_congr (rootedGroupLabelsEquiv (G := G) o), Fintype.card_fun,
      Fintype.card_fun]
    congr 1
    have hc := hT.card_edgeFinset
    have he : Fintype.card (Edge T) = T.edgeFinset.card := by
      rw [Fintype.card_congr (orderedEdgeEquivEdgeSet (Γ := T))]
      simp [SimpleGraph.edgeFinset]
    rw [← he] at hc
    simp only [Fintype.card_subtype_compl (fun v : W => v = o), Fintype.card_subtype_eq]
    omega)

section Region

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {Γ : SimpleGraph V} [DecidableRel Γ.Adj]


/-- The endpoint of a boundary bond in the region. -/
def boundaryVertex (R : Finset V) (e : RegionBoundaryEdge Γ R) : {v // v ∈ R} :=
  if h : e.val.val.1 ∈ R then ⟨e.val.val.1, h⟩ else
    ⟨e.val.val.2, by
      rcases e.property with h' | h'
      · exact False.elim (h h'.1)
      · exact h'.2⟩

/-- A boundary bond as a half-bond at its endpoint in the region. -/
def boundaryHalfEdge (R : Finset V) (e : RegionBoundaryEdge Γ R) :
    (v : {v // v ∈ R}) × IncidentEdge Γ v.val :=
  ⟨boundaryVertex R e, e.val, by
    unfold boundaryVertex
    split_ifs <;> simp⟩

/-- The first endpoint of an internal bond. -/
def internalTail (R : Finset V) (e : RegionInternalEdge Γ R) : {v // v ∈ R} :=
  ⟨e.val.val.1, e.property.1⟩

/-- The second endpoint of an internal bond. -/
def internalHead (R : Finset V) (e : RegionInternalEdge Γ R) : {v // v ∈ R} :=
  ⟨e.val.val.2, e.property.2⟩

/-- The half-bonds of a region: one for each boundary bond and two for each internal bond. -/
def halfEdgeIndex (R : Finset V) :
    RegionBoundaryEdge Γ R ⊕ (RegionInternalEdge Γ R ⊕ RegionInternalEdge Γ R) →
      (v : {v // v ∈ R}) × IncidentEdge Γ v.val
  | .inl e => boundaryHalfEdge R e
  | .inr (.inl e) => ⟨internalTail R e, e.val, Or.inl rfl⟩
  | .inr (.inr e) => ⟨internalHead R e, e.val, Or.inr rfl⟩

/-- The boundary bond, or the internal bond with one of its ends, that belongs to a half-bond. -/
def halfEdgeIndexInverse (R : Finset V)
    (s : (v : {v // v ∈ R}) × IncidentEdge Γ v.val) :
    RegionBoundaryEdge Γ R ⊕ (RegionInternalEdge Γ R ⊕ RegionInternalEdge Γ R) :=
  if h : s.2.val.val.1 ∈ R ∧ s.2.val.val.2 ∈ R then
    if ht : s.2.val.val.1 = s.1.val then .inr (.inl ⟨s.2.val, h⟩)
    else .inr (.inr ⟨s.2.val, h⟩)
  else .inl ⟨s.2.val, by
    rcases s.2.property with ht | ht
    · left
      have hv : s.2.val.val.1 ∈ R := by simpa only [ht] using s.1.property
      exact ⟨hv, fun hh => h ⟨hv, hh⟩⟩
    · right
      have hv : s.2.val.val.2 ∈ R := by simpa only [ht] using s.1.property
      exact ⟨fun hh => h ⟨hh, hv⟩, hv⟩⟩

omit [Fintype V] [DecidableRel Γ.Adj] in
private theorem halfEdgeIndex_left_inv (R : Finset V)
    (s : RegionBoundaryEdge Γ R ⊕ (RegionInternalEdge Γ R ⊕ RegionInternalEdge Γ R)) :
    halfEdgeIndexInverse R (halfEdgeIndex R s) = s := by
  rcases s with e | e | e
  · have hn : ¬ (e.val.val.1 ∈ R ∧ e.val.val.2 ∈ R) := by
      rcases e.property with h | h
      · exact fun hh => h.2 hh.2
      · exact fun hh => h.1 hh.1
    simp [halfEdgeIndexInverse, halfEdgeIndex, boundaryHalfEdge, hn]
  · simp [halfEdgeIndexInverse, halfEdgeIndex, internalTail, e.property]
  · simp [halfEdgeIndexInverse, halfEdgeIndex, internalHead, e.property, ne_of_lt e.val.property.1]

omit [Fintype V] [DecidableRel Γ.Adj] in
private theorem halfEdgeIndex_right_inv (R : Finset V)
    (s : (v : {v // v ∈ R}) × IncidentEdge Γ v.val) :
    halfEdgeIndex R (halfEdgeIndexInverse R s) = s := by
  rcases s with ⟨v, e⟩
  unfold halfEdgeIndexInverse
  split_ifs with hi ht
  · apply Sigma.ext (Subtype.ext ht)
    exact (Subtype.heq_iff_coe_eq (fun f => by
      simp only [halfEdgeIndex, internalTail]
      rw [ht])).mpr rfl
  · have hh : e.val.val.2 = v.val := e.property.resolve_left ht
    apply Sigma.ext (Subtype.ext hh)
    exact (Subtype.heq_iff_coe_eq (fun f => by
      simp only [halfEdgeIndex, internalHead]
      rw [hh])).mpr rfl
  · have hb : ManyBody.IsRegionBoundaryEdge R e.val :=
      ManyBody.IsRegionIncidentEdge.isRegionBoundaryEdge
        (isRegionIncidentEdge_of_regionVertex R v e) hi
    change halfEdgeIndex R (.inl ⟨e.val, hb⟩) = ⟨v, e⟩
    have hv : boundaryVertex R ⟨e.val, hb⟩ = v := by
      unfold boundaryVertex
      split_ifs with htail
      · apply Subtype.ext
        rcases e.property with h | h
        · exact h
        · exact False.elim (hi ⟨htail, by simpa only [h] using v.property⟩)
      · apply Subtype.ext
        exact e.property.resolve_left (fun h => htail (by simpa only [h] using v.property))
    apply Sigma.ext hv
    exact (Subtype.heq_iff_coe_eq (fun f => by
      simp only [halfEdgeIndex, boundaryHalfEdge]
      rw [hv])).mpr rfl

/-- The half-bonds of a region are the boundary bonds and two copies of the internal bonds. -/
def halfEdgeIndexEquiv (R : Finset V) :
    RegionBoundaryEdge Γ R ⊕ (RegionInternalEdge Γ R ⊕ RegionInternalEdge Γ R) ≃
      (v : {v // v ∈ R}) × IncidentEdge Γ v.val where
  toFun := halfEdgeIndex R
  invFun := halfEdgeIndexInverse R
  left_inv := by exact halfEdgeIndex_left_inv R
  right_inv := by exact halfEdgeIndex_right_inv R

/-- The native region incidences regroup as boundary registers, internal tail
registers, and internal head registers. Source: SCP10, regional coordinates,
lines 1765–1920, and the bond-endpoint argument in Section 7, lines 2977–3019. -/
def regionHalfEdgeLabelEquiv (R : Finset V) :
    ((v : {v // v ∈ R}) → IncidentEdge Γ v.val → G) ≃
      (RegionBoundaryEdge Γ R → G) ×
        (RegionInternalEdge Γ R → G) × (RegionInternalEdge Γ R → G) :=
  ((Equiv.piCurry fun (_ : {v // v ∈ R}) (_ : IncidentEdge Γ _) => G).symm.trans
    ((halfEdgeIndexEquiv R).symm.arrowCongr (Equiv.refl G))).trans
    ((Equiv.sumArrowEquivProdArrow _ _ G).trans
      (Equiv.prodCongr (Equiv.refl _) (Equiv.sumArrowEquivProdArrow _ _ G)))

omit [Fintype V] [DecidableRel Γ.Adj] [Group G] [Fintype G] in
/-- The first internal register is the actual tail incidence. Source: SCP10,
regional coordinates, lines 1765–1920, and Section 7, lines 2977–3019. -/
@[simp] theorem regionHalfEdgeLabelEquiv_apply_internal_tail (R : Finset V)
    (α : (v : {v : V // v ∈ R}) → IncidentEdge Γ v.val → G)
    (e : {e : Edge Γ // e.val.1 ∈ R ∧ e.val.2 ∈ R}) :
    (regionHalfEdgeLabelEquiv R α).2.1 e =
      α ⟨e.val.val.1, e.property.1⟩ (edgeLeftIncident e.val) := rfl

omit [Fintype V] [DecidableRel Γ.Adj] [Group G] [Fintype G] in
/-- The second internal register is the actual head incidence. Source: SCP10,
regional coordinates, lines 1765–1920, and Section 7, lines 2977–3019. -/
@[simp] theorem regionHalfEdgeLabelEquiv_apply_internal_head (R : Finset V)
    (α : (v : {v : V // v ∈ R}) → IncidentEdge Γ v.val → G)
    (e : {e : Edge Γ // e.val.1 ∈ R ∧ e.val.2 ∈ R}) :
    (regionHalfEdgeLabelEquiv R α).2.2 e =
      α ⟨e.val.val.2, e.property.2⟩ (edgeRightIncident e.val) := rfl

omit [Fintype V] [DecidableRel Γ.Adj] [Group G] [Fintype G] in
/-- A crossing bond leaving the region reads its tail physical register.
Source: SCP10, regional coordinates, lines 1765–1920, and Section 7, lines 2977–3019. -/
@[simp] theorem regionHalfEdgeLabelEquiv_apply_boundary_tail (R : Finset V)
    (α : (v : {v : V // v ∈ R}) → IncidentEdge Γ v.val → G)
    (e : {e : Edge Γ // ManyBody.IsRegionBoundaryEdge R e}) (ht : e.val.val.1 ∈ R) :
    (regionHalfEdgeLabelEquiv R α).1 e =
      α ⟨e.val.val.1, ht⟩ (edgeLeftIncident e.val) := by
  change Sigma.uncurry α (boundaryHalfEdge R e) =
    Sigma.uncurry α ⟨⟨e.val.val.1, ht⟩, edgeLeftIncident e.val⟩
  apply congrArg (Sigma.uncurry α)
  have hv : boundaryVertex R e = ⟨e.val.val.1, ht⟩ := by
    unfold boundaryVertex
    rw [dite_eq_left ht]
  apply Sigma.ext hv
  exact (Subtype.heq_iff_coe_eq (fun f => by
    change (f.val.1 = (boundaryVertex R e).val ∨ f.val.2 = (boundaryVertex R e).val) ↔ _
    rw [hv])).mpr rfl

omit [Fintype V] [DecidableRel Γ.Adj] [Group G] [Fintype G] in
/-- A crossing bond entering the region reads its head physical register.
Source: SCP10, regional coordinates, lines 1765–1920, and Section 7, lines 2977–3019. -/
@[simp] theorem regionHalfEdgeLabelEquiv_apply_boundary_head (R : Finset V)
    (α : (v : {v : V // v ∈ R}) → IncidentEdge Γ v.val → G)
    (e : {e : Edge Γ // ManyBody.IsRegionBoundaryEdge R e}) (hh : e.val.val.2 ∈ R) :
    (regionHalfEdgeLabelEquiv R α).1 e =
      α ⟨e.val.val.2, hh⟩ (edgeRightIncident e.val) := by
  have ht : e.val.val.1 ∉ R := by
    rcases e.property with h | h
    · exact False.elim (h.2 hh)
    · exact h.1
  change Sigma.uncurry α (boundaryHalfEdge R e) =
    Sigma.uncurry α ⟨⟨e.val.val.2, hh⟩, edgeRightIncident e.val⟩
  apply congrArg (Sigma.uncurry α)
  have hv : boundaryVertex R e = ⟨e.val.val.2, hh⟩ := by
    unfold boundaryVertex
    rw [dite_eq_right ht]
  apply Sigma.ext hv
  exact (Subtype.heq_iff_coe_eq (fun f => by
    change (f.val.1 = (boundaryVertex R e).val ∨ f.val.2 = (boundaryVertex R e).val) ↔ _
    rw [hv])).mpr rfl

/-- The bonds of a tree in a region are the internal bonds that belong to the tree. -/
def regionTreeEdgeEquiv (R : Finset V) (T : SimpleGraph {v : V // v ∈ R})
    (hT : T ≤ Γ.induce (R : Set V)) :
    Edge T ≃ {e : RegionInternalEdge Γ R // T.Adj (internalTail R e) (internalHead R e)} where
  toFun e := ⟨⟨⟨(e.val.1.val, e.val.2.val), e.property.1, hT e.property.2⟩, e.val.1.property,
    e.val.2.property⟩, e.property.2⟩
  invFun e := ⟨(internalTail R e.val, internalHead R e.val), e.val.val.property.1, e.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The vertex labels that are one at the root correspond to the labels of the tree bonds. -/
noncomputable def regionTreeGradientEquiv (R : Finset V)
    (T : SimpleGraph {v : V // v ∈ R}) [DecidableRel T.Adj]
    (hT : T ≤ Γ.induce (R : Set V)) (htree : T.IsTree) (o : {v // v ∈ R}) :
    RootedGroupLabels (G := G) o ≃
      ({e : RegionInternalEdge Γ R // T.Adj (internalTail R e) (internalHead R e)} → G) :=
  (rootedTreeGradientEquiv T htree o).trans
    ((regionTreeEdgeEquiv R T hT).arrowCongr (Equiv.refl G))

omit [Fintype V] [DecidableRel Γ.Adj] in
private theorem regionTreeGradientEquiv_apply (R : Finset V)
    (T : SimpleGraph {v : V // v ∈ R}) [DecidableRel T.Adj]
    (hT : T ≤ Γ.induce (R : Set V)) (htree : T.IsTree) (o : {v // v ∈ R})
    (r : RootedGroupLabels (G := G) o)
    (e : {e : RegionInternalEdge Γ R // T.Adj (internalTail R e) (internalHead R e)}) :
    regionTreeGradientEquiv R T hT htree o r e =
      r.val (internalHead R e.val) * (r.val (internalTail R e.val))⁻¹ := rfl

/-- Boundary coordinates, internal-edge references, normalized vertex labels,
and residual coordinates on the edges outside the chosen spanning tree. -/
abbrev RegularRegionCoordinates (R : Finset V)
    (T : SimpleGraph {v : V // v ∈ R}) (o : {v // v ∈ R}) :=
  ({e : Edge Γ // ManyBody.IsRegionBoundaryEdge R e} → G) ×
    ({e : Edge Γ // e.val.1 ∈ R ∧ e.val.2 ∈ R} → G) ×
    RootedGroupLabels (G := G) o ×
    ({e : {e : Edge Γ // e.val.1 ∈ R ∧ e.val.2 ∈ R} //
      ¬ T.Adj ⟨e.val.val.1, e.property.1⟩ ⟨e.val.val.2, e.property.2⟩} → G)

/-- The coordinates of a regular region from the labels of its half-bonds. -/
noncomputable def decodeCoordinates (R : Finset V)
    (T : SimpleGraph {v : V // v ∈ R}) [DecidableRel T.Adj]
    (hT : T ≤ Γ.induce (R : Set V)) (htree : T.IsTree) (o : {v // v ∈ R})
    (β : (RegionBoundaryEdge Γ R → G) ×
      (RegionInternalEdge Γ R → G) × (RegionInternalEdge Γ R → G)) :
    RegularRegionCoordinates (Γ := Γ) (G := G) R T o :=
  let r := (regionTreeGradientEquiv R T hT htree o).symm
    (fun e => β.2.2 e.val * (β.2.1 e.val)⁻¹)
  (fun e => (r.val (boundaryVertex R e))⁻¹ * β.1 e,
    fun e => (r.val (internalTail R e))⁻¹ * β.2.1 e,
    r, fun e => (r.val (internalHead R e.val))⁻¹ * β.2.2 e.val *
      ((r.val (internalTail R e.val))⁻¹ * β.2.1 e.val)⁻¹)

/-- The labels of the half-bonds of a regular region from its coordinates. -/
def encodeCoordinates (R : Finset V)
    (T : SimpleGraph {v : V // v ∈ R}) [DecidableRel T.Adj] (o : {v // v ∈ R})
    (c : RegularRegionCoordinates (Γ := Γ) (G := G) R T o) :
    (RegionBoundaryEdge Γ R → G) ×
      (RegionInternalEdge Γ R → G) × (RegionInternalEdge Γ R → G) :=
  (fun e => c.2.2.1.val (boundaryVertex R e) * c.1 e,
    fun e => c.2.2.1.val (internalTail R e) * c.2.1 e,
    fun e => c.2.2.1.val (internalHead R e) *
      (if h : T.Adj (internalTail R e) (internalHead R e) then 1 else c.2.2.2 ⟨e, h⟩) *
      c.2.1 e)

omit [Fintype V] [DecidableRel Γ.Adj] in
private theorem decode_encodeCoordinates (R : Finset V)
    (T : SimpleGraph {v : V // v ∈ R}) [DecidableRel T.Adj]
    (hT : T ≤ Γ.induce (R : Set V)) (htree : T.IsTree) (o : {v // v ∈ R})
    (c : RegularRegionCoordinates (Γ := Γ) (G := G) R T o) :
    decodeCoordinates R T hT htree o (encodeCoordinates R T o c) = c := by
  have hr : (regionTreeGradientEquiv R T hT htree o).symm
      (fun e => (encodeCoordinates R T o c).2.2 e.val *
        ((encodeCoordinates R T o c).2.1 e.val)⁻¹) = c.2.2.1 := by
    apply (regionTreeGradientEquiv R T hT htree o).injective
    rw [Equiv.apply_symm_apply]
    funext e
    simp only [encodeCoordinates, dite_eq_left e.property, mul_one, regionTreeGradientEquiv_apply]
    group
  unfold decodeCoordinates
  rw [hr]
  apply Prod.ext
  · funext e
    simp [encodeCoordinates, mul_assoc]
  · apply Prod.ext
    · funext e
      simp [encodeCoordinates, mul_assoc]
    · apply Prod.ext
      · rfl
      · funext e
        simp only [encodeCoordinates]
        group
        split_ifs with he
        · exact False.elim (e.property he)
        · rfl

omit [Fintype V] [DecidableRel Γ.Adj] in
private theorem encode_decodeCoordinates (R : Finset V)
    (T : SimpleGraph {v : V // v ∈ R}) [DecidableRel T.Adj]
    (hT : T ≤ Γ.induce (R : Set V)) (htree : T.IsTree) (o : {v // v ∈ R})
    (β : (RegionBoundaryEdge Γ R → G) ×
      (RegionInternalEdge Γ R → G) × (RegionInternalEdge Γ R → G)) :
    encodeCoordinates R T o (decodeCoordinates R T hT htree o β) = β := by
  let r := (regionTreeGradientEquiv R T hT htree o).symm
    (fun e => β.2.2 e.val * (β.2.1 e.val)⁻¹)
  have hr (e : RegionInternalEdge Γ R)
      (he : T.Adj (internalTail R e) (internalHead R e)) :
      r.val (internalHead R e) * (r.val (internalTail R e))⁻¹ =
        β.2.2 e * (β.2.1 e)⁻¹ := by
    exact congrFun ((regionTreeGradientEquiv R T hT htree o).apply_symm_apply
      (fun f => β.2.2 f.val * (β.2.1 f.val)⁻¹)) ⟨e, he⟩
  apply Prod.ext
  · funext e
    simp [encodeCoordinates, decodeCoordinates, mul_assoc]
  · apply Prod.ext
    · funext e
      simp [encodeCoordinates, decodeCoordinates, mul_assoc]
    · funext e
      change r.val (internalHead R e) *
        (if he : T.Adj (internalTail R e) (internalHead R e) then 1 else
          (r.val (internalHead R e))⁻¹ * β.2.2 e *
            ((r.val (internalTail R e))⁻¹ * β.2.1 e)⁻¹) *
        ((r.val (internalTail R e))⁻¹ * β.2.1 e) = β.2.2 e
      split_ifs with he
      · rw [mul_one, ← mul_assoc, hr e he]
        group
      · group

/-- Source: SCP10, accessible regular virtual labels and reversible blocking,
lines 1765–1920. Every physical half-edge configuration has unique spanning-tree
coordinates. The inverse reconstructs its labels by left multiplication by the
normalized vertex label and the appropriate boundary, reference, or cycle label. -/
noncomputable def regularRegionCoordinatesEquiv (R : Finset V)
    (T : SimpleGraph {v : V // v ∈ R}) [DecidableRel T.Adj]
    (hT : T ≤ Γ.induce (R : Set V)) (htree : T.IsTree) (o : {v // v ∈ R}) :
    ((v : {v : V // v ∈ R}) → IncidentEdge Γ v.val → G) ≃
      RegularRegionCoordinates (Γ := Γ) (G := G) R T o :=
  (regionHalfEdgeLabelEquiv R).trans
    { toFun := decodeCoordinates R T hT htree o
      invFun := encodeCoordinates R T o
      left_inv := by exact encode_decodeCoordinates R T hT htree o
      right_inv := by exact decode_encodeCoordinates R T hT htree o }

omit [Group G] [Fintype G] [Fintype V] [DecidableRel Γ.Adj] in
private theorem regionHalfEdgeLabelEquiv_symm_tail (R : Finset V)
    (β : (RegionBoundaryEdge Γ R → G) ×
      (RegionInternalEdge Γ R → G) × (RegionInternalEdge Γ R → G))
    (e : RegionInternalEdge Γ R) :
    (regionHalfEdgeLabelEquiv R).symm β (internalTail R e) ⟨e.val, Or.inl rfl⟩ = β.2.1 e :=
  congrArg (fun γ => γ.2.1 e) ((regionHalfEdgeLabelEquiv R).apply_symm_apply β)

omit [Group G] [Fintype G] [Fintype V] [DecidableRel Γ.Adj] in
private theorem regionHalfEdgeLabelEquiv_symm_head (R : Finset V)
    (β : (RegionBoundaryEdge Γ R → G) ×
      (RegionInternalEdge Γ R → G) × (RegionInternalEdge Γ R → G))
    (e : RegionInternalEdge Γ R) :
    (regionHalfEdgeLabelEquiv R).symm β (internalHead R e) ⟨e.val, Or.inr rfl⟩ = β.2.2 e :=
  congrArg (fun γ => γ.2.2 e) ((regionHalfEdgeLabelEquiv R).apply_symm_apply β)

omit [Group G] [Fintype G] [Fintype V] [DecidableRel Γ.Adj] in
private theorem regionHalfEdgeLabelEquiv_symm_boundary (R : Finset V)
    (β : (RegionBoundaryEdge Γ R → G) ×
      (RegionInternalEdge Γ R → G) × (RegionInternalEdge Γ R → G))
    (e : RegionBoundaryEdge Γ R) :
    (regionHalfEdgeLabelEquiv R).symm β (boundaryHalfEdge R e).1 (boundaryHalfEdge R e).2 =
      β.1 e :=
  congrArg (fun γ => γ.1 e) ((regionHalfEdgeLabelEquiv R).apply_symm_apply β)

omit [Fintype V] [DecidableRel Γ.Adj] in
/-- Reconstruction at the smaller endpoint of an internal edge. -/
theorem regularRegionCoordinatesEquiv_symm_internal_tail (R : Finset V)
    (T : SimpleGraph {v : V // v ∈ R}) [DecidableRel T.Adj]
    (hT : T ≤ Γ.induce (R : Set V)) (htree : T.IsTree) (o : {v // v ∈ R})
    (c : RegularRegionCoordinates (Γ := Γ) (G := G) R T o)
    (e : {e : Edge Γ // e.val.1 ∈ R ∧ e.val.2 ∈ R}) :
    (regularRegionCoordinatesEquiv R T hT htree o).symm c
        ⟨e.val.val.1, e.property.1⟩ ⟨e.val, Or.inl rfl⟩ =
      c.2.2.1.val ⟨e.val.val.1, e.property.1⟩ * c.2.1 e :=
  regionHalfEdgeLabelEquiv_symm_tail R (encodeCoordinates R T o c) e

omit [Fintype V] [DecidableRel Γ.Adj] in
/-- Reconstruction at the larger endpoint of an internal edge. Tree edges have
unit residual; each remaining edge carries its own cycle residual. -/
theorem regularRegionCoordinatesEquiv_symm_internal_head (R : Finset V)
    (T : SimpleGraph {v : V // v ∈ R}) [DecidableRel T.Adj]
    (hT : T ≤ Γ.induce (R : Set V)) (htree : T.IsTree) (o : {v // v ∈ R})
    (c : RegularRegionCoordinates (Γ := Γ) (G := G) R T o)
    (e : {e : Edge Γ // e.val.1 ∈ R ∧ e.val.2 ∈ R}) :
    (regularRegionCoordinatesEquiv R T hT htree o).symm c
        ⟨e.val.val.2, e.property.2⟩ ⟨e.val, Or.inr rfl⟩ =
      c.2.2.1.val ⟨e.val.val.2, e.property.2⟩ *
        (if h : T.Adj ⟨e.val.val.1, e.property.1⟩ ⟨e.val.val.2, e.property.2⟩ then 1 else c.2.2.2
          ⟨e, h⟩) *
        c.2.1 e :=
  regionHalfEdgeLabelEquiv_symm_head R (encodeCoordinates R T o c) e

omit [Fintype V] [DecidableRel Γ.Adj] in
/-- Reconstruction on a boundary edge whose smaller endpoint lies in the region. -/
theorem regularRegionCoordinatesEquiv_symm_boundary_tail (R : Finset V)
    (T : SimpleGraph {v : V // v ∈ R}) [DecidableRel T.Adj]
    (hT : T ≤ Γ.induce (R : Set V)) (htree : T.IsTree) (o : {v // v ∈ R})
    (c : RegularRegionCoordinates (Γ := Γ) (G := G) R T o)
    (e : Edge Γ) (ht : e.val.1 ∈ R) (hh : e.val.2 ∉ R) :
    (regularRegionCoordinatesEquiv R T hT htree o).symm c
        ⟨e.val.1, ht⟩ ⟨e, Or.inl rfl⟩ =
      c.2.2.1.val ⟨e.val.1, ht⟩ * c.1 ⟨e, Or.inl ⟨ht, hh⟩⟩ := by
  have h := regionHalfEdgeLabelEquiv_symm_boundary R (encodeCoordinates R T o c)
    ⟨e, Or.inl ⟨ht, hh⟩⟩
  have hv : boundaryVertex R ⟨e, Or.inl ⟨ht, hh⟩⟩ = ⟨e.val.1, ht⟩ := by
    unfold boundaryVertex
    exact dite_eq_left ht
  have hs : boundaryHalfEdge R ⟨e, Or.inl ⟨ht, hh⟩⟩ =
      ⟨⟨e.val.1, ht⟩, ⟨e, Or.inl rfl⟩⟩ := by
    apply Sigma.ext hv
    exact (Subtype.heq_iff_coe_eq (fun f => by
      simp only [boundaryHalfEdge]
      rw [hv])).mpr rfl
  have hval := congrArg (fun s => (regionHalfEdgeLabelEquiv R).symm
    (encodeCoordinates R T o c) s.1 s.2) hs
  calc
    _ = _ := hval.symm
    _ = _ := h
    _ = _ := by change c.2.2.1.val (boundaryVertex R _) * _ = _; rw [hv]

omit [Fintype V] [DecidableRel Γ.Adj] in
/-- Reconstruction on a boundary edge whose larger endpoint lies in the region. -/
theorem regularRegionCoordinatesEquiv_symm_boundary_head (R : Finset V)
    (T : SimpleGraph {v : V // v ∈ R}) [DecidableRel T.Adj]
    (hT : T ≤ Γ.induce (R : Set V)) (htree : T.IsTree) (o : {v // v ∈ R})
    (c : RegularRegionCoordinates (Γ := Γ) (G := G) R T o)
    (e : Edge Γ) (ht : e.val.1 ∉ R) (hh : e.val.2 ∈ R) :
    (regularRegionCoordinatesEquiv R T hT htree o).symm c
        ⟨e.val.2, hh⟩ ⟨e, Or.inr rfl⟩ =
      c.2.2.1.val ⟨e.val.2, hh⟩ * c.1 ⟨e, Or.inr ⟨ht, hh⟩⟩ := by
  have h := regionHalfEdgeLabelEquiv_symm_boundary R (encodeCoordinates R T o c)
    ⟨e, Or.inr ⟨ht, hh⟩⟩
  have hv : boundaryVertex R ⟨e, Or.inr ⟨ht, hh⟩⟩ = ⟨e.val.2, hh⟩ := by
    unfold boundaryVertex
    exact dite_eq_right ht
  have hs : boundaryHalfEdge R ⟨e, Or.inr ⟨ht, hh⟩⟩ =
      ⟨⟨e.val.2, hh⟩, ⟨e, Or.inr rfl⟩⟩ := by
    apply Sigma.ext hv
    exact (Subtype.heq_iff_coe_eq (fun f => by
      simp only [boundaryHalfEdge]
      rw [hv])).mpr rfl
  have hval := congrArg (fun s => (regionHalfEdgeLabelEquiv R).symm
    (encodeCoordinates R T o c) s.1 s.2) hs
  calc
    _ = _ := hval.symm
    _ = _ := h
    _ = _ := by change c.2.2.1.val (boundaryVertex R _) * _ = _; rw [hv]

end Region

end TNLean.PEPS
