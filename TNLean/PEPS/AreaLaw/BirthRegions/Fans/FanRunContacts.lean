/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.PEPS.AreaLaw.BirthRegions.Fans.FanRuns
import TNLean.PEPS.AreaLaw.BirthRegions.Fans.SideSubdivision
import QICLean.ManyBody.Sites.Dyadic.DyadicClosure
import TNLean.PEPS.AreaLaw.BirthRegions.Fans.SideSubdivisionMask
import TNLean.PEPS.AreaLaw.BirthRegions.Fans.ElementarySideOpponents
import Mathlib.Analysis.Convex.Topology

/-!
# Contacts between triangles and runs of one cell fan

Two distinct triangles of an actual cell fan have a nontrivial intersection
only when their perimeter segments are consecutive. Their intersection is
then exactly the radial segment from the cell center to their common endpoint.
Consequently, distinct equal-colored run regions have no nontrivial contact.
The statements allow arbitrary origins, integer cell indices, and optional
midpoint subdivisions; they do not require a choice of global colors.

## References

Source: OpenAI, *A two-dimensional area law from a global spectral gap*,
September 24, 2026, Section 11, lines 308–323, `prop:two-families`.
Source revision: `openai/math@adc7f1241b42e322a6451854ab7e4b4c146bf78a`.
Manuscript file:
`preprints/A-two-dimensional-area-law-from-a-global-spectral-gap-September-24-2026/`
`build/sections/10-geometry.tex`.
Independently proved from the manuscript; no upstream Lean proof text is reused.
-/

namespace TNLean.PEPS.AreaLaw.Geometry

private theorem whole_start_ne_end (o : ℝ × ℝ) (ℓ : ℕ) (z : ℤ × ℤ)
    (s : Fin 4) :
    cellFanStart o ℓ z (fun _ ↦ false) ⟨s, 0⟩ ≠
      cellFanEnd o ℓ z (fun _ ↦ false) ⟨s, 0⟩ := by
  exact (cellFan_elementary_geometry o ℓ z (fun _ ↦ false) ⟨s, 0⟩).1

private theorem whole_common_point (o : ℝ × ℝ) (ℓ : ℕ) (z : ℤ × ℤ)
    (s t : Fin 4) (hst : s ≠ t) {x : ℝ × ℝ}
    (hx : x ∈ segment ℝ (cellFanStart o ℓ z (fun _ ↦ false) ⟨s, 0⟩)
      (cellFanEnd o ℓ z (fun _ ↦ false) ⟨s, 0⟩))
    (hy : x ∈ segment ℝ (cellFanStart o ℓ z (fun _ ↦ false) ⟨t, 0⟩)
      (cellFanEnd o ℓ z (fun _ ↦ false) ⟨t, 0⟩)) :
    (t = s + 1 ∧
      cellFanEnd o ℓ z (fun _ ↦ false) ⟨s, 0⟩ =
        cellFanStart o ℓ z (fun _ ↦ false) ⟨t, 0⟩ ∧
      x = cellFanEnd o ℓ z (fun _ ↦ false) ⟨s, 0⟩) ∨
    (s = t + 1 ∧
      cellFanEnd o ℓ z (fun _ ↦ false) ⟨t, 0⟩ =
        cellFanStart o ℓ z (fun _ ↦ false) ⟨s, 0⟩ ∧
      x = cellFanEnd o ℓ z (fun _ ↦ false) ⟨t, 0⟩) := by
  have hsa := congrArg Prod.fst (cellFan_unsplit_endpoints_coordinates o ℓ z s)
  have hsb := congrArg Prod.snd (cellFan_unsplit_endpoints_coordinates o ℓ z s)
  have hta := congrArg Prod.fst (cellFan_unsplit_endpoints_coordinates o ℓ z t)
  have htb := congrArg Prod.snd (cellFan_unsplit_endpoints_coordinates o ℓ z t)
  dsimp only at hsa hsb hta htb
  have hxs := Prod.segment_subset (𝕜 := ℝ) _ _ hx
  have hys := Prod.segment_subset (𝕜 := ℝ) _ _ hy
  have hX : o.1 + (2 : ℝ) ^ ℓ * z.1 < o.1 + 2 ^ ℓ * (z.1 + 1) := by
    have ht : 0 < (2 : ℝ) ^ ℓ := by positivity
    linarith
  have hY : o.2 + (2 : ℝ) ^ ℓ * z.2 < o.2 + 2 ^ ℓ * (z.2 + 1) := by
    have ht : 0 < (2 : ℝ) ^ ℓ := by positivity
    linarith
  fin_cases s <;> fin_cases t <;> norm_num at hst
  all_goals norm_num at hsa hsb hta htb
  all_goals
    simp only [hsa, hsb, hta, htb, Set.mem_prod,
      segment_eq_Icc', Set.mem_Icc, min_self, max_self,
      min_eq_left hX.le, max_eq_right hX.le, min_eq_right hX.le, max_eq_left hX.le,
      min_eq_left hY.le, max_eq_right hY.le, min_eq_right hY.le, max_eq_left hY.le]
      at hxs hys ⊢
  all_goals
    first
    | left; norm_num
      apply Prod.ext <;> dsimp <;> linarith [hxs.1.1, hxs.1.2, hxs.2.1, hxs.2.2,
          hys.1.1, hys.1.2, hys.2.1, hys.2.2]
    | right; norm_num
      apply Prod.ext <;> dsimp <;> linarith [hxs.1.1, hxs.1.2, hxs.2.1, hxs.2.2,
          hys.1.1, hys.1.2, hys.2.1, hys.2.2]
    | exfalso; linarith [hxs.1.1, hxs.1.2, hxs.2.1, hxs.2.2,
        hys.1.1, hys.1.2, hys.2.1, hys.2.2]

private theorem whole_end_of_mem_elementary (o : ℝ × ℝ) (ℓ : ℕ)
    (z : ℤ × ℤ) (split : Fin 4 → Bool) (i : CellFanSlot split)
    (hx : cellFanEnd o ℓ z (fun _ ↦ false) ⟨i.1, 0⟩ ∈
      segment ℝ (cellFanStart o ℓ z split i) (cellFanEnd o ℓ z split i)) :
    cellFanEnd o ℓ z split i = cellFanEnd o ℓ z (fun _ ↦ false) ⟨i.1, 0⟩ := by
  rcases cellFan_elementary_endpoints_cases o ℓ z split i with
    ⟨_, ha, hb⟩ | ⟨_, ha, hm⟩ | ⟨_, hm, hb⟩
  · exact hb
  · rw [ha, hm] at hx
    exact False.elim ((sbtw_midpoint_of_ne ℝ (whole_start_ne_end o ℓ z i.1)).not_swap_right
      (mem_segment_iff_wbtw.mp hx))
  · exact hb

private theorem whole_start_of_mem_elementary (o : ℝ × ℝ) (ℓ : ℕ)
    (z : ℤ × ℤ) (split : Fin 4 → Bool) (i : CellFanSlot split)
    (hx : cellFanStart o ℓ z (fun _ ↦ false) ⟨i.1, 0⟩ ∈
      segment ℝ (cellFanStart o ℓ z split i) (cellFanEnd o ℓ z split i)) :
    cellFanStart o ℓ z split i = cellFanStart o ℓ z (fun _ ↦ false) ⟨i.1, 0⟩ := by
  rcases cellFan_elementary_endpoints_cases o ℓ z split i with
    ⟨_, ha, hb⟩ | ⟨_, ha, hm⟩ | ⟨_, hm, hb⟩
  · exact ha
  · exact ha
  · rw [hm, hb] at hx
    exact False.elim ((sbtw_midpoint_of_ne ℝ (whole_start_ne_end o ℓ z i.1)).not_swap_left
      (mem_segment_iff_wbtw.mp hx))

private theorem distinct_side_inter (o : ℝ × ℝ) (ℓ : ℕ) (z : ℤ × ℤ)
    (split : Fin 4 → Bool) (i j : CellFanSlot split) (hst : i.1 ≠ j.1)
    (hcontact : (segment ℝ (cellFanStart o ℓ z split i) (cellFanEnd o ℓ z split i) ∩
      segment ℝ (cellFanStart o ℓ z split j) (cellFanEnd o ℓ z split j)).Nonempty) :
    (cellFanEnd o ℓ z split i = cellFanStart o ℓ z split j ∧
      segment ℝ (cellFanStart o ℓ z split i) (cellFanEnd o ℓ z split i) ∩
        segment ℝ (cellFanStart o ℓ z split j) (cellFanEnd o ℓ z split j) =
      {cellFanEnd o ℓ z split i}) ∨
    (cellFanEnd o ℓ z split j = cellFanStart o ℓ z split i ∧
      segment ℝ (cellFanStart o ℓ z split i) (cellFanEnd o ℓ z split i) ∩
        segment ℝ (cellFanStart o ℓ z split j) (cellFanEnd o ℓ z split j) =
      {cellFanEnd o ℓ z split j}) := by
  obtain ⟨x, hxi, hxj⟩ := hcontact
  have hwhole (a : CellFanSlot split) := cellFan_elementary_segment_subset_whole o ℓ z split a
  have hpoint := whole_common_point o ℓ z i.1 j.1 hst (hwhole i hxi) (hwhole j hxj)
  have hnotboth (s t : Fin 4) (h : t = s + 1) : s ≠ t + 1 := by
    fin_cases s <;> fin_cases t <;> norm_num at h <;> norm_num
  rcases hpoint with ⟨hnext, he, hx⟩ | ⟨hnext, he, hx⟩
  · have hi := whole_end_of_mem_elementary o ℓ z split i (hx ▸ hxi)
    have hj := whole_start_of_mem_elementary o ℓ z split j ((hx.trans he) ▸ hxj)
    left
    refine ⟨hi.trans (he.trans hj.symm), Set.Subset.antisymm ?_ ?_⟩
    · intro y hy
      rcases whole_common_point o ℓ z i.1 j.1 hst (hwhole i hy.1) (hwhole j hy.2) with
        ⟨_, _, hy'⟩ | ⟨hback, _, _⟩
      · exact (hy'.trans hi.symm : y = _)
      · exact False.elim (hnotboth i.1 j.1 hnext hback)
    · rintro y rfl
      exact ⟨right_mem_segment ℝ _ _, by
        rw [hi, he, ← hj]
        exact left_mem_segment ℝ _ _⟩
  · have hj := whole_end_of_mem_elementary o ℓ z split j (hx ▸ hxj)
    have hi := whole_start_of_mem_elementary o ℓ z split i ((hx.trans he) ▸ hxi)
    right
    refine ⟨hj.trans (he.trans hi.symm), Set.Subset.antisymm ?_ ?_⟩
    · intro y hy
      rcases whole_common_point o ℓ z i.1 j.1 hst (hwhole i hy.1) (hwhole j hy.2) with
        ⟨hback, _, _⟩ | ⟨_, _, hy'⟩
      · exact False.elim (hnotboth j.1 i.1 hnext hback)
      · exact (hy'.trans hj.symm : y = _)
    · rintro y rfl
      exact ⟨by
        rw [hj, he, ← hi]
        exact left_mem_segment ℝ _ _, right_mem_segment ℝ _ _⟩

private theorem first_half_endpoints (o : ℝ × ℝ) (ℓ : ℕ) (z : ℤ × ℤ)
    (split : Fin 4 → Bool) (i : CellFanSlot split)
    (hs : split i.1 = true) (hi : i.2.val = 0) :
    cellFanStart o ℓ z split i = cellFanStart o ℓ z (fun _ ↦ false) ⟨i.1, 0⟩ ∧
      cellFanEnd o ℓ z split i = midpoint ℝ
        (cellFanStart o ℓ z (fun _ ↦ false) ⟨i.1, 0⟩)
        (cellFanEnd o ℓ z (fun _ ↦ false) ⟨i.1, 0⟩) := by
  simpa [hs, hi, midpoint, invOf_eq_inv] using
    cellFan_elementary_endpoints_lineMap o ℓ z split i

private theorem last_half_endpoints (o : ℝ × ℝ) (ℓ : ℕ) (z : ℤ × ℤ)
    (split : Fin 4 → Bool) (i : CellFanSlot split)
    (hs : split i.1 = true) (hi : i.2.val = 1) :
    cellFanStart o ℓ z split i = midpoint ℝ
        (cellFanStart o ℓ z (fun _ ↦ false) ⟨i.1, 0⟩)
        (cellFanEnd o ℓ z (fun _ ↦ false) ⟨i.1, 0⟩) ∧
      cellFanEnd o ℓ z split i = cellFanEnd o ℓ z (fun _ ↦ false) ⟨i.1, 0⟩ := by
  simpa [hs, hi, midpoint, invOf_eq_inv] using
    cellFan_elementary_endpoints_lineMap o ℓ z split i

private theorem perimeter_inter_cases (o : ℝ × ℝ) (ℓ : ℕ) (z : ℤ × ℤ)
    (split : Fin 4 → Bool) (i j : CellFanSlot split) (hij : i ≠ j)
    (hcontact : (segment ℝ (cellFanStart o ℓ z split i) (cellFanEnd o ℓ z split i) ∩
      segment ℝ (cellFanStart o ℓ z split j) (cellFanEnd o ℓ z split j)).Nonempty) :
    (cellFanEnd o ℓ z split i = cellFanStart o ℓ z split j ∧
      segment ℝ (cellFanStart o ℓ z split i) (cellFanEnd o ℓ z split i) ∩
        segment ℝ (cellFanStart o ℓ z split j) (cellFanEnd o ℓ z split j) =
      {cellFanEnd o ℓ z split i}) ∨
    (cellFanEnd o ℓ z split j = cellFanStart o ℓ z split i ∧
      segment ℝ (cellFanStart o ℓ z split i) (cellFanEnd o ℓ z split i) ∩
        segment ℝ (cellFanStart o ℓ z split j) (cellFanEnd o ℓ z split j) =
      {cellFanEnd o ℓ z split j}) := by
  by_cases hside : i.1 = j.1
  · rcases i with ⟨s, u⟩
    rcases j with ⟨t, v⟩
    dsimp only at hside
    subst t
    have huv : u.val ≠ v.val := by
      intro h
      exact hij (Sigma.ext rfl (heq_of_eq (Fin.ext h)))
    cases hs : split s
    · have hu : u.val < 1 := by simpa [hs] using u.isLt
      have hv : v.val < 1 := by simpa [hs] using v.isLt
      exact False.elim (huv (by omega))
    · have hu : u.val = 0 ∨ u.val = 1 := by
        have hlt : u.val < 2 := by simpa [hs] using u.isLt
        omega
      have hv : v.val = 0 ∨ v.val = 1 := by
        have hlt : v.val < 2 := by simpa [hs] using v.isLt
        omega
      have ordered (u v : Fin (if split s then 2 else 1))
          (hu : u.val = 0) (hv : v.val = 1) :
          cellFanEnd o ℓ z split ⟨s, u⟩ = cellFanStart o ℓ z split ⟨s, v⟩ ∧
          segment ℝ (cellFanStart o ℓ z split ⟨s, u⟩) (cellFanEnd o ℓ z split ⟨s, u⟩) ∩
            segment ℝ (cellFanStart o ℓ z split ⟨s, v⟩)
              (cellFanEnd o ℓ z split ⟨s, v⟩) = {cellFanEnd o ℓ z split ⟨s, u⟩} := by
        obtain ⟨ha, hm⟩ := first_half_endpoints o ℓ z split ⟨s, u⟩ hs hu
        obtain ⟨hm', hb⟩ := last_half_endpoints o ℓ z split ⟨s, v⟩ hs hv
        rw [ha, hm, hm', hb]
        exact ⟨rfl, segment_midpoint_inter_segment _ _⟩
      rcases hu with hu | hu <;> rcases hv with hv | hv
      · exact False.elim (huv (hu.trans hv.symm))
      · exact Or.inl (ordered u v hu hv)
      · have h := ordered v u hv hu
        exact Or.inr ⟨h.1, by simpa only [Set.inter_comm] using h.2⟩
      · exact False.elim (huv (hu.trans hv.symm))
  · exact distinct_side_inter o ℓ z split i j hside hcontact

/-- Two distinct fan triangles have a nontrivial intersection only along the
radial edge of two consecutive perimeter segments. The common edge is exact.
Source: area-law Section 11, lines 308–323, `prop:two-families`. -/
theorem cellFanPolygons_nontrivial_inter_cases
    (o : ℝ × ℝ) (ℓ : ℕ) (z : ℤ × ℤ)
    (split : Fin 4 → Bool) (i j : CellFanSlot split)
    (hij : i ≠ j)
    (hcontact : ((cellFanPolygon o ℓ z split i).region ∩
      (cellFanPolygon o ℓ z split j).region).Nontrivial) :
    (cellFanEnd o ℓ z split i = cellFanStart o ℓ z split j ∧
      (cellFanPolygon o ℓ z split i).region ∩
        (cellFanPolygon o ℓ z split j).region =
      segment ℝ (cellFanCenter o ℓ z) (cellFanEnd o ℓ z split i)) ∨
    (cellFanEnd o ℓ z split j = cellFanStart o ℓ z split i ∧
      (cellFanPolygon o ℓ z split i).region ∩
        (cellFanPolygon o ℓ z split j).region =
      segment ℝ (cellFanCenter o ℓ z) (cellFanEnd o ℓ z split j)) := by
  have houter : (segment ℝ (cellFanStart o ℓ z split i) (cellFanEnd o ℓ z split i) ∩
      segment ℝ (cellFanStart o ℓ z split j) (cellFanEnd o ℓ z split j)).Nonempty := by
    by_contra h
    have he := Set.not_nonempty_iff_eq_empty.mp h
    rw [cellFanPolygons_inter_eq o ℓ z split i j, he, convexJoin_empty_right,
      Set.union_empty] at hcontact
    exact Set.not_nontrivial_singleton hcontact
  rcases perimeter_inter_cases o ℓ z split i j hij houter with ⟨hadj, hinter⟩ |
    ⟨hadj, hinter⟩
  · left
    refine ⟨hadj, ?_⟩
    rw [cellFanPolygons_inter_eq o ℓ z split i j, hinter, convexJoin_singletons]
    exact Set.union_eq_right.mpr (Set.singleton_subset_iff.mpr (left_mem_segment ℝ _ _))
  · right
    refine ⟨hadj, ?_⟩
    rw [cellFanPolygons_inter_eq o ℓ z split i j, hinter, convexJoin_singletons]
    exact Set.union_eq_right.mpr (Set.singleton_subset_iff.mpr (left_mem_segment ℝ _ _))

/-- Distinct actual run regions with a nontrivial intersection have opposite
colors. No adjacency between their triangles is supplied as a hypothesis.
Source: area-law Section 11, lines 313–323, `prop:two-families`. -/
theorem cellFanRunRegions_contact_colors_ne
    (o : ℝ × ℝ) (ℓ : ℕ) (z : ℤ × ℤ) (split : Fin 4 → Bool)
    (family : CellFanSlot split → Fin 2)
    (R T : CellFanRun o ℓ z split family)
    (hRT : R ≠ T)
    (hcontact : (cellFanRunRegion o ℓ z split family R ∩
      cellFanRunRegion o ℓ z split family T).Nontrivial) :
    ∀ i ∈ R.supp, ∀ j ∈ T.supp, family i ≠ family j := by
  obtain ⟨x, hx, hxc⟩ := hcontact.exists_ne (cellFanCenter o ℓ z)
  obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hx.1
  obtain ⟨hiR, hxi⟩ := Set.mem_iUnion.mp hxi
  obtain ⟨j, hxj⟩ := Set.mem_iUnion.mp hx.2
  obtain ⟨hjT, hxj⟩ := Set.mem_iUnion.mp hxj
  have hi : (cellFanRunGraph o ℓ z split family).connectedComponentMk i = R :=
    (SimpleGraph.ConnectedComponent.mem_supp_iff R i).mp hiR
  have hj : (cellFanRunGraph o ℓ z split family).connectedComponentMk j = T :=
    (SimpleGraph.ConnectedComponent.mem_supp_iff T j).mp hjT
  have hcomponents : (cellFanRunGraph o ℓ z split family).connectedComponentMk i ≠
      (cellFanRunGraph o ℓ z split family).connectedComponentMk j := by
    rwa [hi, hj]
  have hij : i ≠ j := fun h ↦ hcomponents (h ▸ rfl)
  have hc : cellFanCenter o ℓ z ∈
      (cellFanPolygon o ℓ z split i).region ∩ (cellFanPolygon o ℓ z split j).region := by
    rw [cellFanPolygons_inter_eq]
    exact Or.inl rfl
  have htri : ((cellFanPolygon o ℓ z split i).region ∩
      (cellFanPolygon o ℓ z split j).region).Nontrivial :=
    Set.nontrivial_of_mem_mem_ne ⟨hxi, hxj⟩ hc hxc
  have hadj : cellFanEnd o ℓ z split i = cellFanStart o ℓ z split j ∨
      cellFanEnd o ℓ z split j = cellFanStart o ℓ z split i := by
    rcases cellFanPolygons_nontrivial_inter_cases o ℓ z split i j hij htri with h | h
    · exact Or.inl h.1
    · exact Or.inr h.1
  have hcolors := cellFanRun_adjacent_colors_ne o ℓ z split family i j hadj hcomponents
  intro u hu v hv
  have hu' := (SimpleGraph.ConnectedComponent.mem_supp_iff R u).mp hu
  have hv' := (SimpleGraph.ConnectedComponent.mem_supp_iff T v).mp hv
  have hui := cellFanRun_color_eq o ℓ z split family u i (hu'.trans hi.symm)
  have hvj := cellFanRun_color_eq o ℓ z split family v j (hv'.trans hj.symm)
  rwa [hui, hvj]

end TNLean.PEPS.AreaLaw.Geometry

section FanFrontiers

open ManyBody (dyadicCell)

namespace TNLean.PEPS.AreaLaw.Geometry

/-- The frontier of a finite closed-cover member lies on the outer boundary
or meets another member. Auxiliary to area-law Section 11, `prop:two-families`,
lines 308–323 and 545–559. -/
theorem finiteCover_frontier_subset {ι : Type*} [Finite ι]
    (Q : Set (ℝ × ℝ)) (P : ι → Set (ℝ × ℝ)) (hclosed : ∀ i, IsClosed (P i))
    (hcover : (⋃ i, P i) = closure Q) (i : ι) :
    frontier (P i) ⊆ frontier Q ∪ ⋃ j : {j : ι // j ≠ i}, P i ∩ P j.val := by
  classical
  intro x hx
  have hxi : x ∈ P i := (hclosed i).frontier_subset hx
  by_cases hxQ : x ∈ frontier Q
  · exact Or.inl hxQ
  right
  by_cases hother : ∃ j, j ≠ i ∧ x ∈ P j
  · obtain ⟨j, hji, hxj⟩ := hother
    exact Set.mem_iUnion.mpr ⟨⟨j, hji⟩, hxi, hxj⟩
  have hxclosed : x ∈ closure Q := hcover ▸ Set.mem_iUnion.mpr ⟨i, hxi⟩
  have hxint : x ∈ interior Q := by
    rw [← closure_sdiff_frontier Q]
    exact ⟨hxclosed, hxQ⟩
  let T : Set (ℝ × ℝ) := ⋃ j : {j : ι // j ≠ i}, P j.val
  have hT : IsClosed T := isClosed_iUnion_of_finite fun j ↦ hclosed j.val
  have hxnot : x ∉ T := by
    intro hxT
    obtain ⟨j, hxj⟩ := Set.mem_iUnion.mp hxT
    exact hother ⟨j.val, j.property, hxj⟩
  have hsub : interior Q ∩ Tᶜ ⊆ P i := by
    intro y hy
    have hyclosed : y ∈ closure Q := subset_closure (interior_subset hy.1)
    obtain ⟨j, hyj⟩ := Set.mem_iUnion.mp (hcover.symm ▸ hyclosed)
    by_cases hji : j = i
    · exact hji ▸ hyj
    · exact False.elim (hy.2 (Set.mem_iUnion.mpr ⟨⟨j, hji⟩, hyj⟩))
  have hxin : x ∈ interior (P i) :=
    interior_maximal hsub (isOpen_interior.inter hT.isOpen_compl) ⟨hxint, hxnot⟩
  exact False.elim ((mem_frontier_iff_notMem_interior hxi).mp hx hxin)

/-- An actual fan triangle is a closed finite convex hull.
Auxiliary to area-law Section 11, `prop:two-families`, lines 308–316 and 545–559. -/
private theorem fan_polygon_isClosed (o : ℝ × ℝ) (ℓ : ℕ) (z : ℤ × ℤ)
    (split : Fin 4 → Bool) (i : CellFanSlot split) :
    IsClosed (cellFanPolygon o ℓ z split i).region := by
  change IsClosed (convexHull ℝ {cellFanCenter o ℓ z,
    cellFanStart o ℓ z split i, cellFanEnd o ℓ z split i})
  exact (((Set.finite_singleton (cellFanEnd o ℓ z split i)).insert
    (cellFanStart o ℓ z split i)).insert (cellFanCenter o ℓ z)).isClosed_convexHull ℝ

/-- Every actual fan-triangle boundary point lies on the outer cell boundary
or an actual radial segment. Source: Section 11, `prop:two-families`,
lines 299–323, and `geometry:initial-stars`, lines 333–370. -/
theorem cellFanPolygon_frontier_subset_outer_and_radials (o : ℝ × ℝ)
    (ℓ : ℕ) (z : ℤ × ℤ) (split : Fin 4 → Bool) (i : CellFanSlot split) :
    frontier (cellFanPolygon o ℓ z split i).region ⊆
      frontier (dyadicCell o ℓ z) ∪ ⋃ j : CellFanSlot split,
        segment ℝ (cellFanCenter o ℓ z) (cellFanEnd o ℓ z split j) := by
  intro x hx
  rcases finiteCover_frontier_subset (dyadicCell o ℓ z)
      (fun j ↦ (cellFanPolygon o ℓ z split j).region)
      (fan_polygon_isClosed o ℓ z split) (cellFanPolygons_cover o ℓ z split) i hx with
    hxcell | hxother
  · exact Or.inl hxcell
  right
  obtain ⟨⟨j, hji⟩, hinter⟩ := Set.mem_iUnion.mp hxother
  by_cases hxc : x = cellFanCenter o ℓ z
  · subst x
    exact Set.mem_iUnion.mpr ⟨i, left_mem_segment ℝ _ _⟩
  have hc : cellFanCenter o ℓ z ∈ (cellFanPolygon o ℓ z split i).region ∩
      (cellFanPolygon o ℓ z split j).region := by
    rw [cellFanPolygons_inter_eq]
    exact Or.inl rfl
  have hcontact := Set.nontrivial_of_mem_mem_ne hinter hc hxc
  rcases cellFanPolygons_nontrivial_inter_cases o ℓ z split i j hji.symm hcontact with
    ⟨_, heq⟩ | ⟨_, heq⟩
  · exact Set.mem_iUnion.mpr ⟨i, heq ▸ hinter⟩
  · exact Set.mem_iUnion.mpr ⟨j, heq ▸ hinter⟩

end TNLean.PEPS.AreaLaw.Geometry

end FanFrontiers
