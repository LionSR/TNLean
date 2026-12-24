/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.AreaLaw.BirthRegions.Fans.ElementarySideOpponents
public import QICLean.ManyBody.Sites.Dyadic.DyadicClosure
public import TNLean.PEPS.AreaLaw.BirthRegions.Fans.SideSubdivisionMask
public import TNLean.PEPS.AreaLaw.BirthRegions.Fans.CellContacts
public import Mathlib.Analysis.Convex.Topology

/-!
# Reciprocal opponents of elementary sides

For dilation width at least two, consider an actual reference fine cell at an
index at least the initial layer index and at least 50,000,000. Each elementary
side has a unique opposing region: the initial dummy neighborhood or an actual
distinct fine cell. An actual candidate fine cell at or above the initial
layer index is its opponent exactly when it is distinct from the reference
and has positive-length contact with the elementary side.
When the initial layer also has index at least 50,000,000, the elementary
segments of the two cells match with reversed endpoints, and each selects the
other as its opponent. These geometric statements provide the consistency needed to assign
opposite labels across an interface; no labels are assigned here.

Source: OpenAI, *A two-dimensional area law from a global spectral gap*,
September 24, 2026, Section 11, `prop:two-families`, lines 299–323.
Source revision: `openai/math@adc7f1241b42e322a6451854ab7e4b4c146bf78a`.
Independently proved from the manuscript; no upstream Lean proof text is reused.
-/

@[expose] public section

open ManyBody (convex_closure_dyadicCell dyadicCell fineLayerIndices)

noncomputable section

namespace TNLean.PEPS.AreaLaw.Geometry

private theorem segment_contact_of_marks (o : ℝ × ℝ) (ℓ : ℕ) (z : ℤ × ℤ)
    {a b : ℝ × ℝ} (ha : a ∈ beltCellMarks o ℓ z) (hb : b ∈ beltCellMarks o ℓ z)
    (hne : a ≠ b) : segment ℝ a b ⊆ closure (dyadicCell o ℓ z) ∧
      (segment ℝ a b ∩ closure (dyadicCell o ℓ z)).Nontrivial := by
  have hsub := (convex_closure_dyadicCell o ℓ z).segment_subset
    (beltCellMarks_subset_closure_dyadicCell o ℓ z ha)
    (beltCellMarks_subset_closure_dyadicCell o ℓ z hb)
  exact ⟨hsub, (Set.nontrivial_of_mem_mem_ne (left_mem_segment ℝ _ _)
    (right_mem_segment ℝ _ _) hne).mono (fun _ hx ↦ ⟨hx, hsub hx⟩)⟩

/-- The unique actual opposing region, with `none` denoting the dummy region.
Source: area-law Section 11, `prop:two-families`, lines 299–316. -/
def elementarySideOpponent (o : ℝ × ℝ) (k₀ k : ℕ)
    (Z : Finset (ℤ × ℤ)) (C : ℕ) (z : ℤ × ℤ)
    (i : CellFanSlot (fineLayerSplitMask o k₀ k Z C z))
    (hC : 2 ≤ C) (hk : 50000000 ≤ k) (hk₀ : k₀ ≤ k)
    (hz : z ∈ fineLayerIndices o k (fineScaleIndex k) Z C) :
    Option (ℕ × (ℤ × ℤ)) :=
  Classical.choose (exists_unique_elementarySide_opponent o k₀ k Z C z i
    hC hk hk₀ hz).exists

/-- A given actual fine cell is the selected opponent exactly when it is
distinct from the reference and has positive-length contact with its side.
Source: area-law Section 11, `prop:two-families`, lines 299–316. -/
theorem elementarySideOpponent_eq_some_iff_contact (o : ℝ × ℝ) (k₀ k h : ℕ)
    (Z : Finset (ℤ × ℤ)) (C : ℕ) (z w : ℤ × ℤ)
    (i : CellFanSlot (fineLayerSplitMask o k₀ k Z C z))
    (hC : 2 ≤ C) (hk : 50000000 ≤ k) (hk₀ : k₀ ≤ k) (hh₀ : k₀ ≤ h)
    (hz : z ∈ fineLayerIndices o k (fineScaleIndex k) Z C)
    (hw : w ∈ fineLayerIndices o h (fineScaleIndex h) Z C) :
    elementarySideOpponent o k₀ k Z C z i hC hk hk₀ hz = some (h, w) ↔
      (k, z) ≠ (h, w) ∧ (segment ℝ
        (cellFanStart o (fineScaleIndex k) z (fineLayerSplitMask o k₀ k Z C z) i)
        (cellFanEnd o (fineScaleIndex k) z (fineLayerSplitMask o k₀ k Z C z) i) ∩
        closure (dyadicCell o (fineScaleIndex h) w)).Nontrivial := by
  constructor
  · intro he
    have hspec := Classical.choose_spec
      (exists_unique_elementarySide_opponent o k₀ k Z C z i hC hk hk₀ hz).exists
    rw [show Classical.choose
      (exists_unique_elementarySide_opponent o k₀ k Z C z i hC hk hk₀ hz).exists =
        some (h, w) from he] at hspec
    exact ⟨hspec.2.2.1,
      (Set.nontrivial_of_mem_mem_ne (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
        (cellFan_elementary_geometry o (fineScaleIndex k) z
          (fineLayerSplitMask o k₀ k Z C z) i).1).mono
        (fun _ hx ↦ ⟨hx, hspec.2.2.2 hx⟩)⟩
  · rintro ⟨hne, hcontact⟩
    obtain ⟨j, _, ha, hb⟩ := fineLayer_elementary_contact_match o k₀ k h Z C z w
      hC hk hk₀ hh₀ hz hw hne i hcontact
    exact (exists_unique_elementarySide_opponent o k₀ k Z C z i hC hk hk₀ hz).unique
      (Classical.choose_spec
        (exists_unique_elementarySide_opponent o k₀ k Z C z i hC hk hk₀ hz).exists)
      ⟨hh₀, hw, hne, (segment_contact_of_marks o (fineScaleIndex h) w
        (ha.symm ▸ (cellFan_vertices_mem_beltCellMarks o (fineScaleIndex h) w
          (fineLayerSplitMask o k₀ h Z C w)).2 j |>.2)
        (hb.symm ▸ (cellFan_vertices_mem_beltCellMarks o (fineScaleIndex h) w
          (fineLayerSplitMask o k₀ h Z C w)).2 j |>.1)
        (cellFan_elementary_geometry o (fineScaleIndex k) z
          (fineLayerSplitMask o k₀ k Z C z) i).1).1⟩

/-- A candidate cell is the selected opponent exactly when one of its actual
slots matches the reference slot with reversed endpoints and selects the
reference cell in return. No matching or reciprocity is assumed.
Source: area-law Section 11, `prop:two-families`, lines 299–323. -/
theorem elementarySideOpponent_reciprocal_iff (o : ℝ × ℝ) (k₀ k h : ℕ)
    (Z : Finset (ℤ × ℤ)) (C : ℕ) (z w : ℤ × ℤ)
    (i : CellFanSlot (fineLayerSplitMask o k₀ k Z C z))
    (hC : 2 ≤ C) (h₀ : 50000000 ≤ k₀) (hk₀ : k₀ ≤ k) (hh₀ : k₀ ≤ h)
    (hz : z ∈ fineLayerIndices o k (fineScaleIndex k) Z C)
    (hw : w ∈ fineLayerIndices o h (fineScaleIndex h) Z C) :
    elementarySideOpponent o k₀ k Z C z i hC (h₀.trans hk₀) hk₀ hz = some (h, w) ↔
      (k, z) ≠ (h, w) ∧
      ∃ j : CellFanSlot (fineLayerSplitMask o k₀ h Z C w),
        j.1 = i.1 + 2 ∧
        cellFanStart o (fineScaleIndex k) z (fineLayerSplitMask o k₀ k Z C z) i =
          cellFanEnd o (fineScaleIndex h) w (fineLayerSplitMask o k₀ h Z C w) j ∧
        cellFanEnd o (fineScaleIndex k) z (fineLayerSplitMask o k₀ k Z C z) i =
          cellFanStart o (fineScaleIndex h) w (fineLayerSplitMask o k₀ h Z C w) j ∧
        elementarySideOpponent o k₀ h Z C w j hC (h₀.trans hh₀) hh₀ hw = some (k, z) := by
  constructor
  · intro he
    obtain ⟨hne, hcontact⟩ := (elementarySideOpponent_eq_some_iff_contact
      o k₀ k h Z C z w i hC (h₀.trans hk₀) hk₀ hh₀ hz hw).mp he
    obtain ⟨j, hj, ha, hb⟩ := fineLayer_elementary_contact_match o k₀ k h Z C z w
      hC (h₀.trans hk₀) hk₀ hh₀ hz hw hne i hcontact
    exact ⟨hne, j, hj, ha, hb,
      (elementarySideOpponent_eq_some_iff_contact o k₀ h k Z C w z j
        hC (h₀.trans hh₀) hh₀ hk₀ hw hz).mpr ⟨hne.symm,
          (segment_contact_of_marks o (fineScaleIndex k) z
            (hb ▸ (cellFan_vertices_mem_beltCellMarks o (fineScaleIndex k) z
              (fineLayerSplitMask o k₀ k Z C z)).2 i |>.2)
            (ha ▸ (cellFan_vertices_mem_beltCellMarks o (fineScaleIndex k) z
              (fineLayerSplitMask o k₀ k Z C z)).2 i |>.1)
            (cellFan_elementary_geometry o (fineScaleIndex h) w
              (fineLayerSplitMask o k₀ h Z C w) j).1).2⟩⟩
  · rintro ⟨hne, j, _, ha, hb, _⟩
    exact (elementarySideOpponent_eq_some_iff_contact o k₀ k h Z C z w i
      hC (h₀.trans hk₀) hk₀ hh₀ hz hw).mpr ⟨hne,
        (segment_contact_of_marks o (fineScaleIndex h) w
          (ha.symm ▸ (cellFan_vertices_mem_beltCellMarks o (fineScaleIndex h) w
            (fineLayerSplitMask o k₀ h Z C w)).2 j |>.2)
          (hb.symm ▸ (cellFan_vertices_mem_beltCellMarks o (fineScaleIndex h) w
            (fineLayerSplitMask o k₀ h Z C w)).2 j |>.1)
          (cellFan_elementary_geometry o (fineScaleIndex k) z
            (fineLayerSplitMask o k₀ k Z C z) i).1).2⟩

end TNLean.PEPS.AreaLaw.Geometry

section FanSideContacts

open ManyBody (dyadicCell dyadicCellCorner fineLayerIndices)

namespace TNLean.PEPS.AreaLaw.Geometry

private theorem convexJoin_subset_base_union_interior
    (Q S : Set (ℝ × ℝ)) (c : ℝ × ℝ) (hQ : Convex ℝ Q)
    (hc : c ∈ interior Q) (hS : S ⊆ closure Q) :
    convexJoin ℝ {c} S ⊆ S ∪ interior Q := by
  intro x hx
  obtain ⟨a, ha, u, hu, hseg⟩ := mem_convexJoin.mp hx
  have ha' : a = c := ha
  subst a
  by_cases hxu : x = u
  · exact Or.inl (hxu.symm ▸ hu)
  by_cases hxc : x = c
  · exact Or.inr (hxc.symm ▸ hc)
  exact Or.inr (hQ.openSegment_interior_closure_subset_interior hc (hS hu)
    (mem_openSegment_of_ne_left_right (Ne.symm hxc) (Ne.symm hxu) hseg))

private theorem center_mem_interior (o : ℝ × ℝ) (ℓ : ℕ) (z : ℤ × ℤ) :
    cellFanCenter o ℓ z ∈ interior (dyadicCell o ℓ z) := by
  rw [dyadicCell, interior_prod_eq, interior_Ico, interior_Ico]
  have ht : 0 < (2 : ℝ) ^ ℓ := by positivity
  simp only [Set.mem_prod, Set.mem_Ioo, cellFanCenter]
  constructor <;> constructor <;> linarith

private theorem fan_inter_eq_of_disjoint_interior
    (o : ℝ × ℝ) (ℓ : ℕ) (z : ℤ × ℤ) (split : Fin 4 → Bool)
    (i : CellFanSlot split) (T : Set (ℝ × ℝ))
    (hT : Disjoint (interior (dyadicCell o ℓ z)) T) :
    (cellFanPolygon o ℓ z split i).region ∩ T =
      segment ℝ (cellFanStart o ℓ z split i) (cellFanEnd o ℓ z split i) ∩ T := by
  have hjoin : convexJoin ℝ {cellFanCenter o ℓ z}
      (segment ℝ (cellFanStart o ℓ z split i) (cellFanEnd o ℓ z split i)) =
      (cellFanPolygon o ℓ z split i).region :=
    convexJoin_singleton_segment _ _ _
  have hbase : segment ℝ (cellFanStart o ℓ z split i) (cellFanEnd o ℓ z split i) ⊆
      (cellFanPolygon o ℓ z split i).region := by
    rw [← hjoin]
    exact subset_convexJoin_right (Set.singleton_nonempty _)
  have hclosed : segment ℝ (cellFanStart o ℓ z split i) (cellFanEnd o ℓ z split i) ⊆
      closure (dyadicCell o ℓ z) := fun x hx ↦
    (cellFanPolygons_cover o ℓ z split) ▸ (Set.mem_iUnion.mpr ⟨i, hbase hx⟩)
  have hQ : Convex ℝ (dyadicCell o ℓ z) := by
    unfold dyadicCell
    exact (convex_Ico _ _).prod (convex_Ico _ _)
  have hboundary := convexJoin_subset_base_union_interior (dyadicCell o ℓ z)
    (segment ℝ (cellFanStart o ℓ z split i) (cellFanEnd o ℓ z split i))
    (cellFanCenter o ℓ z) hQ (center_mem_interior o ℓ z) hclosed
  rw [hjoin] at hboundary
  apply Set.Subset.antisymm
  · intro x hx
    rcases hboundary hx.1 with hb | hi
    · exact ⟨hb, hx.2⟩
    · exact False.elim (Set.disjoint_left.mp hT hi hx.2)
  · exact fun _ hx ↦ ⟨hbase hx.1, hx.2⟩

private theorem whole_side_disjoint_interior (o : ℝ × ℝ) (ℓ : ℕ)
    (z : ℤ × ℤ) (s : Fin 4) :
    Disjoint (interior (dyadicCell o ℓ z)) (dyadicCellSide o ℓ z s) := by
  apply Set.disjoint_left.mpr
  intro x hx hs
  let a := cellFanStart o ℓ z (fun _ ↦ false) ⟨s, 0⟩
  let b := cellFanEnd o ℓ z (fun _ ↦ false) ⟨s, 0⟩
  let p := dyadicCellCorner o ℓ z (0, 0)
  let q := dyadicCellCorner o ℓ z (1, 1)
  have hx' : (p.1 < x.1 ∧ x.1 < q.1) ∧ (p.2 < x.2 ∧ x.2 < q.2) := by
    simpa [p, q, dyadicCellCorner, dyadicCell, interior_prod_eq, interior_Ico] using hx
  have hseg : x ∈ segment ℝ a b := hs
  have hcoords := Prod.segment_subset (𝕜 := ℝ) a b hseg
  have haxis : (a.1 = b.1 ∧ (a.1 = p.1 ∨ a.1 = q.1)) ∨
      (a.2 = b.2 ∧ (a.2 = p.2 ∨ a.2 = q.2)) :=
    (cellFan_elementary_geometry o ℓ z (fun _ ↦ false) ⟨s, 0⟩).2
  rcases haxis with
    ⟨he, hboundary⟩ | ⟨he, hboundary⟩
  · have hxcoord : x.1 = a.1 := by
      simpa only [← he, segment_same, Set.mem_singleton_iff] using hcoords.1
    rcases hboundary with hboundary | hboundary <;> linarith [hx'.1.1, hx'.1.2]
  · have hxcoord : x.2 = a.2 := by
      simpa only [← he, segment_same, Set.mem_singleton_iff] using hcoords.2
    rcases hboundary with hboundary | hboundary <;> linarith [hx'.2.1, hx'.2.2]

/-- A fan triangle meets every whole side of its own square precisely where its
elementary base meets that side. All optional midpoint subdivisions are allowed.
Source: area-law Section 11, lines 299–323, `prop:two-families`. -/
theorem cellFanPolygon_inter_dyadicCellSide
    (o : ℝ × ℝ) (ℓ : ℕ) (z : ℤ × ℤ)
    (split : Fin 4 → Bool) (i : CellFanSlot split) (s : Fin 4) :
    (cellFanPolygon o ℓ z split i).region ∩ dyadicCellSide o ℓ z s =
      segment ℝ (cellFanStart o ℓ z split i) (cellFanEnd o ℓ z split i) ∩
        dyadicCellSide o ℓ z s := by
  exact fan_inter_eq_of_disjoint_interior o ℓ z split i _
    (whole_side_disjoint_interior o ℓ z s)

/-- The intersection of a fan triangle with a distinct actual fine-cell closure
is exactly the intersection of its elementary base with that closure. This holds
at all layers and widths, including empty and singleton contacts.
Source: area-law Section 11, lines 299–323, `prop:two-families`. -/
theorem fineLayer_cellFanPolygon_inter_closedCell_eq
    (o : ℝ × ℝ) (k h : ℕ) (Z : Finset (ℤ × ℤ)) (C : ℕ)
    (z w : ℤ × ℤ) (split : Fin 4 → Bool) (i : CellFanSlot split)
    (hz : z ∈ fineLayerIndices o k (fineScaleIndex k) Z C)
    (hw : w ∈ fineLayerIndices o h (fineScaleIndex h) Z C)
    (hne : (k, z) ≠ (h, w)) :
    (cellFanPolygon o (fineScaleIndex k) z split i).region ∩
        closure (dyadicCell o (fineScaleIndex h) w) =
      segment ℝ (cellFanStart o (fineScaleIndex k) z split i)
          (cellFanEnd o (fineScaleIndex k) z split i) ∩
        closure (dyadicCell o (fineScaleIndex h) w) := by
  apply fan_inter_eq_of_disjoint_interior
  exact ((fineLayer_cells_disjoint o k h Z C z w hz hw hne).mono_left
    interior_subset).closure_right isOpen_interior

end TNLean.PEPS.AreaLaw.Geometry

end FanSideContacts
