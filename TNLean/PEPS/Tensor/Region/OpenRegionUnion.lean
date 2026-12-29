/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Tensor.Region.OpenRegionContraction

/-!
# Joining two open PEPS tensors

An edge between two disjoint regions belongs to both boundaries. Contracting
exactly these common labels yields the open tensor of the union, with no
multiplicity from edges outside. This is the regional contraction convention
of arXiv:2011.12127, Section IV.C.1, lines 2003–2008.
-/

@[expose] public section

open ManyBody (Edge IsRegionIncidentEdge IsRegionBoundaryEdge)

namespace TNLean.PEPS.OpenRegion

variable {V : Type*} [LinearOrder V] {Γ : SimpleGraph V} {d : ℕ}

/-- Bond labels on a specified class of edges. -/
abbrev Labels [DecidableRel Γ.Adj] (A : Tensor Γ d) (p : Edge Γ → Prop) :=
  (e : {e : Edge Γ // p e}) → Fin (A.bondDim e.val)

/-- Edges connecting two disjoint regions. -/
abbrev bridge (R S : Finset V) (e : Edge Γ) : Prop :=
  IsRegionIncidentEdge R e ∧ IsRegionIncidentEdge S e

/-- Boundary edges of `R` that do not meet `S`. -/
abbrev exterior (R S : Finset V) (e : Edge Γ) : Prop :=
  IsRegionBoundaryEdge R e ∧ ¬ IsRegionIncidentEdge S e

/-- A disjoint partition of an edge class `p` into two classes `q` and `r`. -/
structure Split (p q r : Edge Γ → Prop) : Prop where
  /-- Every edge of `p` lies in `q` or `r`, and conversely. -/
  cover : ∀ e, p e ↔ q e ∨ r e
  /-- The two classes do not meet. -/
  disjoint : ∀ e, q e → r e → False

namespace Split

variable [DecidableRel Γ.Adj] {p q r : Edge Γ → Prop} (s : Split p q r) (A : Tensor Γ d)

open scoped Classical in
/-- Restrict labels to each of two disjoint classes. -/
noncomputable def equiv : Labels A p ≃ Labels A q × Labels A r where
  toFun x := (fun e ↦ x ⟨e.val, (s.cover _).mpr (.inl e.property)⟩,
    fun e ↦ x ⟨e.val, (s.cover _).mpr (.inr e.property)⟩)
  invFun x e := if h : q e.val then x.1 ⟨e.val, h⟩
    else x.2 ⟨e.val, ((s.cover _).mp e.property).resolve_left h⟩
  left_inv x := by funext e; dsimp only; split_ifs <;> rfl
  right_inv x := by
    apply Prod.ext <;> funext e <;> dsimp only
    · rw [dite_eq_left e.property]
    · rw [dite_eq_right (fun h ↦ s.disjoint _ h e.property)]

theorem first (x : Labels A q) (y : Labels A r) {e : Edge Γ} {hp : p e} (hq : q e) :
    (s.equiv A).symm (x, y) ⟨e, hp⟩ = x ⟨e, hq⟩ :=
  congrFun (congrArg Prod.fst ((s.equiv A).apply_symm_apply (x, y))) ⟨e, hq⟩

theorem second (x : Labels A q) (y : Labels A r) {e : Edge Γ} {hp : p e} (hr : r e) :
    (s.equiv A).symm (x, y) ⟨e, hp⟩ = y ⟨e, hr⟩ :=
  congrFun (congrArg Prod.snd ((s.equiv A).apply_symm_apply (x, y))) ⟨e, hr⟩

end Split

variable {R S : Finset V}

/-- The boundary of a union consists of the two exterior parts. -/
theorem union (hd : Disjoint R S) :
    Split (IsRegionBoundaryEdge (G := Γ) (R ∪ S)) (exterior R S) (exterior S R) := by
  have h := Finset.disjoint_left.mp hd
  constructor <;> intro e <;>
    simp only [exterior, IsRegionBoundaryEdge, IsRegionIncidentEdge, Finset.mem_union] <;> grind

/-- Split off the common bonds from the first boundary. -/
theorem first (hd : Disjoint R S) :
    Split (IsRegionBoundaryEdge (G := Γ) R) (exterior R S) (bridge R S) := by
  have h := Finset.disjoint_left.mp hd
  constructor <;> intro e <;>
    simp only [exterior, bridge, IsRegionBoundaryEdge, IsRegionIncidentEdge] <;> grind

/-- Split off the common bonds from the second boundary. -/
theorem second (hd : Disjoint R S) :
    Split (IsRegionBoundaryEdge (G := Γ) S) (bridge R S) (exterior S R) := by
  have h := Finset.disjoint_left.mp hd
  constructor <;> intro e <;>
    simp only [exterior, bridge, IsRegionBoundaryEdge, IsRegionIncidentEdge] <;> grind

private abbrev inside (R : Finset V) (e : Edge Γ) : Prop := e.val.1 ∈ R ∧ e.val.2 ∈ R

private theorem incident (R : Finset V) :
    Split (IsRegionIncidentEdge (G := Γ) R) (IsRegionBoundaryEdge R) (inside R) := by
  constructor <;> intro e <;>
    simp only [inside, IsRegionBoundaryEdge, IsRegionIncidentEdge] <;> tauto

private theorem insideUnion (hd : Disjoint R S) :
    Split (inside (Γ := Γ) (R ∪ S)) (bridge R S) (fun e ↦ inside R e ∨ inside S e) := by
  have h := Finset.disjoint_left.mp hd
  constructor <;> intro e <;>
    simp only [inside, bridge, IsRegionIncidentEdge, Finset.mem_union] <;> grind

private theorem insideParts (hd : Disjoint R S) :
    Split (fun e : Edge Γ ↦ inside R e ∨ inside S e) (inside R) (inside S) :=
  ⟨fun _ ↦ Iff.rfl, fun _ hr hs ↦ Finset.disjoint_left.mp hd hr.1 hs.1⟩

variable [Fintype V] [DecidableRel Γ.Adj]

private lemma sum_inside (A : Tensor Γ d) (R : Finset V) (x : RegionBoundaryConfig A R)
    (σ : RegionPhysicalConfig (d := d) R) :
    openRegionWeight A R x σ = ∑ z : Labels A (inside R),
      regionIncidentWeight A R (((incident R).equiv A).symm (x, z)) σ := by
  classical
  rw [openRegionWeight, ← Equiv.sum_comp ((incident R).equiv A).symm, Fintype.sum_prod_type]
  have h (y : RegionBoundaryConfig A R) (z : Labels A (inside R)) :
      regionIncidentBoundaryLabel A R (((incident R).equiv A).symm (y, z)) = y :=
    congrArg Prod.fst (((incident R).equiv A).apply_symm_apply (y, z))
  simp_rw [h]
  simp

omit [Fintype V] in
private lemma left_label (A : Tensor Γ d) (hd : Disjoint R S)
    (x : Labels A (exterior R S)) (y : Labels A (exterior S R))
    (b : Labels A (bridge R S)) (u : Labels A (inside R)) (v : Labels A (inside S))
    (e : Edge Γ) (he : IsRegionIncidentEdge R e) (h : IsRegionIncidentEdge (R ∪ S) e) :
    ((incident (R ∪ S)).equiv A).symm (((union hd).equiv A).symm (x, y),
      ((insideUnion hd).equiv A).symm (b, ((insideParts hd).equiv A).symm (u, v))) ⟨e, h⟩ =
      ((incident R).equiv A).symm (((first hd).equiv A).symm (x, b), u) ⟨e, he⟩ := by
  rcases ((incident R).cover e).mp he with hb | hi
  · rw [(incident R).first A _ _ hb]
    rcases ((first hd).cover e).mp hb with hx | hx
    · rw [(incident _).first A _ _ (((union hd).cover _).mpr (.inl hx)),
        (union hd).first A _ _ hx, (first hd).first A _ _ hx]
    · rw [(incident _).second A _ _ (((insideUnion hd).cover _).mpr (.inl hx)),
        (insideUnion hd).first A _ _ hx, (first hd).second A _ _ hx]
  · rw [(incident R).second A _ _ hi,
      (incident _).second A _ _ (((insideUnion hd).cover _).mpr (.inr (.inl hi))),
      (insideUnion hd).second A _ _ (Or.inl hi), (insideParts hd).first A _ _ hi]

omit [Fintype V] in
private lemma right_label (A : Tensor Γ d) (hd : Disjoint R S)
    (x : Labels A (exterior R S)) (y : Labels A (exterior S R))
    (b : Labels A (bridge R S)) (u : Labels A (inside R)) (v : Labels A (inside S))
    (e : Edge Γ) (he : IsRegionIncidentEdge S e) (h : IsRegionIncidentEdge (R ∪ S) e) :
    ((incident (R ∪ S)).equiv A).symm (((union hd).equiv A).symm (x, y),
      ((insideUnion hd).equiv A).symm (b, ((insideParts hd).equiv A).symm (u, v))) ⟨e, h⟩ =
      ((incident S).equiv A).symm (((second hd).equiv A).symm (b, y), v) ⟨e, he⟩ := by
  rcases ((incident S).cover e).mp he with hb | hi
  · rw [(incident S).first A _ _ hb]
    rcases ((second hd).cover e).mp hb with hx | hx
    · rw [(incident _).second A _ _ (((insideUnion hd).cover _).mpr (.inl hx)),
        (insideUnion hd).first A _ _ hx, (second hd).first A _ _ hx]
    · rw [(incident _).first A _ _ (((union hd).cover _).mpr (.inr hx)),
        (union hd).second A _ _ hx, (second hd).second A _ _ hx]
  · rw [(incident S).second A _ _ hi,
      (incident _).second A _ _ (((insideUnion hd).cover _).mpr (.inr (.inr hi))),
      (insideUnion hd).second A _ _ (Or.inr hi), (insideParts hd).second A _ _ hi]

/-- **Joining disjoint open regions.** Contract the common labels once and leave
all remaining boundary labels open. No nonzero bond dimensions are needed. -/
theorem openRegionWeight_union (A : Tensor Γ d) (hd : Disjoint R S)
    (x : Labels A (exterior R S)) (y : Labels A (exterior S R))
    (σ : RegionPhysicalConfig (d := d) (R ∪ S)) :
    openRegionWeight A (R ∪ S) (((union hd).equiv A).symm (x, y)) σ =
      ∑ b : Labels A (bridge R S),
        openRegionWeight A R (((first hd).equiv A).symm (x, b))
            (fun w ↦ σ ⟨w, Finset.mem_union_left _ w.property⟩) *
          openRegionWeight A S (((second hd).equiv A).symm (b, y))
            (fun w ↦ σ ⟨w, Finset.mem_union_right _ w.property⟩) := by
  classical
  simp_rw [sum_inside]
  rw [← Equiv.sum_comp ((insideUnion hd).equiv A).symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [← Equiv.sum_comp ((insideParts hd).equiv A).symm, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [regionIncidentWeight, ← Equiv.prod_comp (Equiv.Finset.union R S hd), Fintype.prod_sum_type]
  simp only [Equiv.Finset.union_inl, Equiv.Finset.union_inr, regionIncidentWeight]
  congr 1
  · refine Finset.prod_congr rfl fun w _ ↦ ?_
    congr 1
    funext e
    exact left_label A hd x y b u v _ (isRegionIncidentEdge_of_regionVertex R w e) _
  · refine Finset.prod_congr rfl fun w _ ↦ ?_
    congr 1
    funext e
    exact right_label A hd x y b u v _ (isRegionIncidentEdge_of_regionVertex S w e) _

end TNLean.PEPS.OpenRegion
