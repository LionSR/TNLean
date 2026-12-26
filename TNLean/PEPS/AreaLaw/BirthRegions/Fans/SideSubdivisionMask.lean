/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.ManyBody.Sites.Dyadic.DyadicClosure
public import TNLean.PEPS.AreaLaw.BirthRegions.Fans.CellFans
import TNLean.PEPS.AreaLaw.BirthRegions.Fans.SideSubdivision
import TNLean.PEPS.AreaLaw.BirthRegions.Fans.CellContacts
import QICLean.ManyBody.Sites.Template.DistanceLayers
import QICLean.ManyBody.Sites.Dyadic.LayerPartition
import TNLean.PEPS.AreaLaw.BirthRegions.Layers.AdjacentScales
import TNLean.PEPS.AreaLaw.BirthRegions.Layers.MeshGeometry
import Mathlib.Analysis.Normed.Affine.Convex

/-!
# Side subdivisions determined by actual opposing corners

Each side of an actual fine-layer cell is split precisely when its midpoint
is a corner of an actual fine cell at or above the starting layer. Every such
corner on a resulting elementary segment is an endpoint of that segment.
The mask uses all actual fine cells, including the cells outside the belts.

It also contains the following results.

* `TNLean.PEPS.AreaLaw.Geometry.fineLayer_elementary_contact_match`: matching actual elementary
  sides.

## References

Source: OpenAI, *A two-dimensional area law from a global spectral gap*,
September 24, 2026, Section 11, lines 299–310.
Source revision: `openai/math@adc7f1241b42e322a6451854ab7e4b4c146bf78a`.
Manuscript file:
`preprints/A-two-dimensional-area-law-from-a-global-spectral-gap-September-24-2026/`
`build/sections/10-geometry.tex`.
Independently proved from the manuscript; no upstream Lean proof text is reused.
-/

@[expose] public section

open ManyBody (dyadicCell dyadicCellCorner fineLayerIndices)

section SideSubdivisionMask

noncomputable section

namespace TNLean.PEPS.AreaLaw.Geometry

/-- Split a whole side exactly when its midpoint is an actual fine-cell corner
at or above the starting layer. Source: area-law Section 11, lines 299–310. -/
def fineLayerSplitMask (o : ℝ × ℝ) (k₀ k : ℕ) (Z : Finset (ℤ × ℤ))
    (C : ℕ) (z : ℤ × ℤ) : Fin 4 → Bool := by
  classical
  exact fun s ↦ decide (∃ h ≥ k₀,
    ∃ w ∈ fineLayerIndices o h (fineScaleIndex h) Z C,
    ∃ ε : Fin 2 × Fin 2, dyadicCellCorner o (fineScaleIndex h) w ε = midpoint ℝ
      (cellFanStart o (fineScaleIndex k) z (fun _ ↦ false) ⟨s, 0⟩)
      (cellFanEnd o (fineScaleIndex k) z (fun _ ↦ false) ⟨s, 0⟩))

/-- The actual midpoint mask has exactly the prescribed corner witnesses.
Source: area-law Section 11, lines 299–310. -/
theorem fineLayerSplitMask_eq_true_iff (o : ℝ × ℝ) (k₀ k : ℕ)
    (Z : Finset (ℤ × ℤ)) (C : ℕ) (z : ℤ × ℤ) (s : Fin 4) :
    fineLayerSplitMask o k₀ k Z C z s = true ↔
      ∃ h ≥ k₀, ∃ w ∈ fineLayerIndices o h (fineScaleIndex h) Z C,
      ∃ ε : Fin 2 × Fin 2, dyadicCellCorner o (fineScaleIndex h) w ε = midpoint ℝ
        (cellFanStart o (fineScaleIndex k) z (fun _ ↦ false) ⟨s, 0⟩)
        (cellFanEnd o (fineScaleIndex k) z (fun _ ↦ false) ⟨s, 0⟩) := by
  classical
  simp only [fineLayerSplitMask, ge_iff_le, Bool.false_eq_true, ↓dreduceIte, Fin.isValue,
    Prod.exists, Fin.exists_fin_two, decide_eq_true_eq]

private theorem side_interpolation (c : ℝ × ℝ) (r : ℝ) (s : Fin 4) (u : ℝ) :
    c + r • cellFanSideVector s u =
    AffineMap.lineMap (c + r • cellFanSideVector s (-1)) (c + r • cellFanSideVector s 1)
      ((u + 1) / 2) := by
  rw [AffineMap.lineMap_apply_module]
  fin_cases s <;> apply Prod.ext <;> simp [cellFanSideVector] <;> ring

/-- The indexed elementary endpoints are the whole-side affine parametrization
at the corresponding subdivision parameters. Source: Section 11,
`prop:two-families`, lines 299–310. -/
theorem cellFan_elementary_endpoints_lineMap (o : ℝ × ℝ) (ℓ : ℕ) (z : ℤ × ℤ)
    (split : Fin 4 → Bool) (i : CellFanSlot split) :
    cellFanStart o ℓ z split i = AffineMap.lineMap
        (cellFanStart o ℓ z (fun _ ↦ false) ⟨i.1, 0⟩)
        (cellFanEnd o ℓ z (fun _ ↦ false) ⟨i.1, 0⟩)
        (if split i.1 then (i.2.val : ℝ) / 2 else 0) ∧
      cellFanEnd o ℓ z split i = AffineMap.lineMap
        (cellFanStart o ℓ z (fun _ ↦ false) ⟨i.1, 0⟩)
        (cellFanEnd o ℓ z (fun _ ↦ false) ⟨i.1, 0⟩)
        (if split i.1 then ((i.2.val : ℝ) + 1) / 2 else 1) := by
  have hs := side_interpolation (cellFanCenter o ℓ z) ((2 : ℝ) ^ ℓ / 2) i.1
    (if split i.1 then (i.2.val : ℝ) - 1 else -1)
  have he := side_interpolation (cellFanCenter o ℓ z) ((2 : ℝ) ^ ℓ / 2) i.1
    (if split i.1 then (i.2.val : ℝ) else 1)
  simp only [cellFanStart_eq, cellFanEnd_eq, Bool.false_eq_true, ite_false]
  constructor
  · convert hs using 2; split_ifs <;> ring
  · convert he using 2; split_ifs <;> ring

/-- Every optional elementary side is the whole side or one of its midpoint halves.
Source: area-law Section 11, lines 299–310. -/
theorem cellFan_elementary_endpoints_cases (o : ℝ × ℝ) (ℓ : ℕ) (z : ℤ × ℤ)
    (split : Fin 4 → Bool) (i : CellFanSlot split) :
    let a := cellFanStart o ℓ z (fun _ ↦ false) ⟨i.1, 0⟩
    let b := cellFanEnd o ℓ z (fun _ ↦ false) ⟨i.1, 0⟩
    (split i.1 = false ∧ cellFanStart o ℓ z split i = a ∧
      cellFanEnd o ℓ z split i = b) ∨
    (split i.1 = true ∧ cellFanStart o ℓ z split i = a ∧
      cellFanEnd o ℓ z split i = midpoint ℝ a b) ∨
    (split i.1 = true ∧ cellFanStart o ℓ z split i = midpoint ℝ a b ∧
      cellFanEnd o ℓ z split i = b) := by
  dsimp only
  obtain ⟨hs, he⟩ := cellFan_elementary_endpoints_lineMap o ℓ z split i
  cases hm : split i.1
  · exact Or.inl ⟨rfl, by simpa [hm] using hs, by simpa [hm] using he⟩
  · have hj : i.2.val = 0 ∨ i.2.val = 1 := by
      have hlt := i.2.isLt
      simp [hm] at hlt
      omega
    rcases hj with hj | hj
    · exact Or.inr (Or.inl ⟨rfl, by simpa [hm, hj] using hs,
        by simpa [hm, hj, midpoint, invOf_eq_inv] using he⟩)
    · exact Or.inr (Or.inr ⟨rfl, by simpa [hm, hj, midpoint, invOf_eq_inv] using hs,
        by simpa [hm, hj] using he⟩)

/-- An elementary segment lies on its whole cell side for every optional midpoint mask.
Source: area-law Section 11, lines 299–310. -/
theorem cellFan_elementary_segment_subset_whole (o : ℝ × ℝ) (ℓ : ℕ)
    (z : ℤ × ℤ) (split : Fin 4 → Bool) (i : CellFanSlot split) :
    segment ℝ (cellFanStart o ℓ z split i) (cellFanEnd o ℓ z split i) ⊆
      segment ℝ (cellFanStart o ℓ z (fun _ ↦ false) ⟨i.1, 0⟩)
        (cellFanEnd o ℓ z (fun _ ↦ false) ⟨i.1, 0⟩) := by
  rcases cellFan_elementary_endpoints_cases o ℓ z split i with ⟨_, ha, hb⟩ |
    ⟨_, ha, hm⟩ | ⟨_, hm, hb⟩
  · rw [ha, hb]
  · rw [ha, hm]
    exact (convex_segment (𝕜 := ℝ) _ _).segment_subset (left_mem_segment _ _ _)
      (midpoint_mem_segment (𝕜 := ℝ) _ _)
  · rw [hm, hb]
    exact (convex_segment (𝕜 := ℝ) _ _).segment_subset (midpoint_mem_segment (𝕜 := ℝ) _ _)
      (right_mem_segment _ _ _)

/-- The two halves of a segment meet exactly at its midpoint. -/
theorem segment_midpoint_inter_segment {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (a b : E) :
    segment ℝ a (midpoint ℝ a b) ∩ segment ℝ (midpoint ℝ a b) b = {midpoint ℝ a b} := by
  refine Set.eq_singleton_iff_unique_mem.mpr
    ⟨⟨right_mem_segment ℝ _ _, left_mem_segment ℝ _ _⟩, fun x hx ↦ ?_⟩
  have h₁ := dist_add_dist_of_mem_segment hx.1
  have h₂ := dist_add_dist_of_mem_segment hx.2
  have h₃ := dist_add_dist_of_mem_segment (midpoint_mem_segment (𝕜 := ℝ) a b)
  have h₄ := dist_triangle a x b
  have h₅ := dist_nonneg (x := x) (y := midpoint ℝ a b)
  rw [dist_comm (midpoint ℝ a b) x] at h₂
  exact dist_eq_zero.mp (by linarith)

private theorem trichotomy_on_first_half {a b x : ℝ × ℝ}
    (hthree : x = a ∨ x = midpoint ℝ a b ∨ x = b)
    (hx : x ∈ segment ℝ a (midpoint ℝ a b)) : x = a ∨ x = midpoint ℝ a b := by
  by_cases hab : a = b
  · simpa [hab] using hthree
  rcases hthree with ha | hm | hb
  · exact Or.inl ha
  · exact Or.inr hm
  · exact False.elim ((sbtw_midpoint_of_ne ℝ hab).not_swap_right
      (mem_segment_iff_wbtw.mp (hb ▸ hx)))

private theorem trichotomy_on_last_half {a b x : ℝ × ℝ}
    (hthree : x = a ∨ x = midpoint ℝ a b ∨ x = b)
    (hx : x ∈ segment ℝ (midpoint ℝ a b) b) : x = midpoint ℝ a b ∨ x = b := by
  have hthree' : x = b ∨ x = midpoint ℝ b a ∨ x = a := by
    rcases hthree with ha | hm | hb
    · exact Or.inr (Or.inr ha)
    · exact Or.inr (Or.inl (by simpa only [midpoint_comm] using hm))
    · exact Or.inl hb
  have hx' : x ∈ segment ℝ b (midpoint ℝ b a) := by
    simpa only [segment_symm, midpoint_comm] using hx
  simpa only [midpoint_comm] using (trichotomy_on_first_half hthree' hx').symm

/-- Every actual opposing fine-cell corner on a segment of the actual midpoint
subdivision is one of that segment's endpoints.
Source: area-law Section 11, lines 299–310. -/
theorem fineLayer_corner_on_elementarySide (o : ℝ × ℝ) (k₀ k h : ℕ)
    (Z : Finset (ℤ × ℤ)) (C : ℕ) (z w : ℤ × ℤ)
    (i : CellFanSlot (fineLayerSplitMask o k₀ k Z C z)) (ε : Fin 2 × Fin 2)
    (hC : 2 ≤ C) (hk : 50000000 ≤ k)
    (hz : z ∈ fineLayerIndices o k (fineScaleIndex k) Z C) (hh : k₀ ≤ h)
    (hw : w ∈ fineLayerIndices o h (fineScaleIndex h) Z C)
    (hside : dyadicCellCorner o (fineScaleIndex h) w ε ∈ segment ℝ
      (cellFanStart o (fineScaleIndex k) z (fineLayerSplitMask o k₀ k Z C z) i)
      (cellFanEnd o (fineScaleIndex k) z (fineLayerSplitMask o k₀ k Z C z) i)) :
    dyadicCellCorner o (fineScaleIndex h) w ε =
        cellFanStart o (fineScaleIndex k) z (fineLayerSplitMask o k₀ k Z C z) i ∨
      dyadicCellCorner o (fineScaleIndex h) w ε =
        cellFanEnd o (fineScaleIndex k) z (fineLayerSplitMask o k₀ k Z C z) i := by
  have hwhole := cellFan_elementary_segment_subset_whole o (fineScaleIndex k) z
    (fineLayerSplitMask o k₀ k Z C z) i hside
  have hthree := fineLayer_corner_on_side o k h Z C z w i.1 ε hC hk hz hw hwhole
  rcases cellFan_elementary_endpoints_cases o (fineScaleIndex k) z
    (fineLayerSplitMask o k₀ k Z C z) i with ⟨hmask, ha, hb⟩ |
      ⟨_, ha, hm⟩ | ⟨_, hm, hb⟩
  · rw [ha, hb]
    rcases hthree with hx | hx | hx
    · exact Or.inl hx
    · have ht := (fineLayerSplitMask_eq_true_iff o k₀ k Z C z i.1).mpr
        ⟨h, hh, w, hw, ε, hx⟩
      simp [hmask] at ht
    · exact Or.inr hx
  · rw [ha, hm] at hside ⊢
    exact trichotomy_on_first_half hthree hside
  · rw [hm, hb] at hside ⊢
    exact trichotomy_on_last_half hthree hside

end TNLean.PEPS.AreaLaw.Geometry

end

end SideSubdivisionMask

section ActualSideMatching

/-!
## Matching actual elementary sides

Every elementary segment of an actual fine cell which has positive-length
contact with another actual fine cell is the elementary segment of that
other cell, with the opposite orientation. The midpoint choices are those
determined by actual corners at or above the starting layer.

Source: OpenAI, *A two-dimensional area law from a global spectral gap*,
September 24, 2026, Section 11, `prop:two-families`, lines 299–306, and
`geometry:initial-stars`, lines 352–356.
Source revision: `openai/math@adc7f1241b42e322a6451854ab7e4b4c146bf78a`.
Independently proved from the manuscript; no upstream Lean proof text is reused.
-/

namespace TNLean.PEPS.AreaLaw.Geometry

private def tangent (s : Fin 4) : (ℝ × ℝ) →ᵃ[ℝ] ℝ :=
  match s.val with
  | 0 => AffineMap.snd
  | 1 => -AffineMap.fst
  | 2 => -AffineMap.snd
  | _ => AffineMap.fst

private def normal (s : Fin 4) : (ℝ × ℝ) →ᵃ[ℝ] ℝ :=
  if s.val % 2 = 0 then AffineMap.fst else AffineMap.snd

private def normalSign (s : Fin 4) : ℝ := if s.val < 2 then 1 else -1

private theorem tangent_sidePoint (c : ℝ × ℝ) (r : ℝ) (s : Fin 4) (u : ℝ) :
    tangent s (c + r • cellFanSideVector s u) = tangent s c + r * u := by
  fin_cases s <;> norm_num [tangent, cellFanSideVector] <;> ring

private theorem normal_sidePoint (c : ℝ × ℝ) (r : ℝ) (s : Fin 4) (u : ℝ) :
    normal s (c + r • cellFanSideVector s u) = normal s c + r * normalSign s := by
  fin_cases s <;> norm_num [normal, normalSign, cellFanSideVector]

private theorem tangent_normal_injective (s : Fin 4) {x y : ℝ × ℝ}
    (hn : normal s x = normal s y) (ht : tangent s x = tangent s y) : x = y := by
  fin_cases s <;> apply Prod.ext <;> norm_num [normal, tangent] at hn ht ⊢ <;> linarith

private theorem tangent_opposite (s : Fin 4) : tangent (s + 2) = -tangent s := by
  fin_cases s <;> ext x <;> norm_num [tangent]

private theorem normal_endpoints (o : ℝ × ℝ) (ℓ : ℕ) (z : ℤ × ℤ)
    (split : Fin 4 → Bool) (i : CellFanSlot split) :
    normal i.1 (cellFanStart o ℓ z split i) =
        normal i.1 (cellFanCenter o ℓ z) + (2 : ℝ) ^ ℓ / 2 * normalSign i.1 ∧
      normal i.1 (cellFanEnd o ℓ z split i) =
        normal i.1 (cellFanCenter o ℓ z) + (2 : ℝ) ^ ℓ / 2 * normalSign i.1 := by
  rw [cellFanStart_eq, cellFanEnd_eq]
  exact ⟨normal_sidePoint _ _ _ _, normal_sidePoint _ _ _ _⟩

private theorem tangent_endpoints (o : ℝ × ℝ) (ℓ : ℕ) (z : ℤ × ℤ)
    (split : Fin 4 → Bool) (i : CellFanSlot split) :
    tangent i.1 (cellFanStart o ℓ z split i) = tangent i.1 (cellFanCenter o ℓ z) +
        (2 : ℝ) ^ ℓ / 2 * (if split i.1 then (i.2.val : ℝ) - 1 else -1) ∧
      tangent i.1 (cellFanEnd o ℓ z split i) = tangent i.1 (cellFanCenter o ℓ z) +
        (2 : ℝ) ^ ℓ / 2 * (if split i.1 then (i.2.val : ℝ) else 1) := by
  rw [cellFanStart_eq, cellFanEnd_eq]
  exact ⟨tangent_sidePoint _ _ _ _, tangent_sidePoint _ _ _ _⟩

private theorem tangent_start_lt_end (o : ℝ × ℝ) (ℓ : ℕ) (z : ℤ × ℤ)
    (split : Fin 4 → Bool) (i : CellFanSlot split) :
    tangent i.1 (cellFanStart o ℓ z split i) <
      tangent i.1 (cellFanEnd o ℓ z split i) := by
  obtain ⟨ha, hb⟩ := tangent_endpoints o ℓ z split i
  rw [ha, hb]
  have hq : 0 < (2 : ℝ) ^ ℓ / 2 := by positivity
  split_ifs <;> linarith

private theorem normal_mem_segment (o : ℝ × ℝ) (ℓ : ℕ) (z : ℤ × ℤ)
    (split : Fin 4 → Bool) (i : CellFanSlot split) {x : ℝ × ℝ}
    (hx : x ∈ segment ℝ (cellFanStart o ℓ z split i) (cellFanEnd o ℓ z split i)) :
    normal i.1 x = normal i.1 (cellFanCenter o ℓ z) +
      (2 : ℝ) ^ ℓ / 2 * normalSign i.1 := by
  have hx' := Set.mem_image_of_mem (normal i.1) hx
  rw [image_segment, (normal_endpoints o ℓ z split i).1,
    (normal_endpoints o ℓ z split i).2] at hx'
  simpa using hx'

private theorem endpoints_reversed (o : ℝ × ℝ) (ℓ j : ℕ) (z w : ℤ × ℤ)
    (split split' : Fin 4 → Bool) (i : CellFanSlot split) (n : CellFanSlot split')
    (hop : n.1 = i.1 + 2)
    (heq : segment ℝ (cellFanStart o ℓ z split i) (cellFanEnd o ℓ z split i) =
      segment ℝ (cellFanStart o j w split' n) (cellFanEnd o j w split' n)) :
    cellFanStart o ℓ z split i = cellFanEnd o j w split' n ∧
      cellFanEnd o ℓ z split i = cellFanStart o j w split' n := by
  have hi := tangent_start_lt_end o ℓ z split i
  have hn := tangent_start_lt_end o j w split' n
  rw [hop, tangent_opposite] at hn
  change -tangent i.1 (cellFanStart o j w split' n) <
    -tangent i.1 (cellFanEnd o j w split' n) at hn
  have hn' : tangent i.1 (cellFanEnd o j w split' n) <
      tangent i.1 (cellFanStart o j w split' n) := by linarith
  have hp := congrArg (Set.image (tangent i.1)) heq
  rw [image_segment, image_segment, segment_eq_Icc hi.le,
    segment_symm, segment_eq_Icc hn'.le] at hp
  obtain ⟨ha, hb⟩ := (Set.Icc_eq_Icc_iff hi.le).mp hp
  have hna : cellFanEnd o j w split' n ∈
      segment ℝ (cellFanStart o ℓ z split i) (cellFanEnd o ℓ z split i) := by
    rw [heq]
    exact right_mem_segment _ _ _
  have hnb : cellFanStart o j w split' n ∈
      segment ℝ (cellFanStart o ℓ z split i) (cellFanEnd o ℓ z split i) := by
    rw [heq]
    exact left_mem_segment _ _ _
  constructor
  · exact tangent_normal_injective i.1
      ((normal_endpoints o ℓ z split i).1.trans
        (normal_mem_segment o ℓ z split i hna).symm) ha
  · exact tangent_normal_injective i.1
      ((normal_endpoints o ℓ z split i).2.trans
        (normal_mem_segment o ℓ z split i hnb).symm) hb

private theorem nontrivial_side_inter_eq (o : ℝ × ℝ) (ℓ : ℕ) (z : ℤ × ℤ)
    (s t : Fin 4)
    (h : (dyadicCellSide o ℓ z s ∩ dyadicCellSide o ℓ z t).Nontrivial) : s = t := by
  by_contra hne
  rcases h with ⟨x, hx, y, hy, hxy⟩
  have hx₁ := normal_mem_segment o ℓ z (fun _ ↦ false) ⟨s, 0⟩ hx.1
  have hx₂ := normal_mem_segment o ℓ z (fun _ ↦ false) ⟨t, 0⟩ hx.2
  have hy₁ := normal_mem_segment o ℓ z (fun _ ↦ false) ⟨s, 0⟩ hy.1
  have hy₂ := normal_mem_segment o ℓ z (fun _ ↦ false) ⟨t, 0⟩ hy.2
  have hq : 0 < (2 : ℝ) ^ ℓ / 2 := by positivity
  dsimp only at hx₁ hx₂ hy₁ hy₂
  have hst : s.val ≠ t.val := fun h ↦ hne (Fin.ext h)
  by_cases hp : s.val % 2 = t.val % 2
  · -- Opposite sides: the same normal coordinate with opposite signs.
    have hn : normal s = normal t := by simp only [normal, hp]
    have hsgn : normalSign s = -normalSign t ∧ normalSign t ≠ 0 := by
      unfold normalSign; split_ifs <;> first | omega | norm_num
    rw [hn, hx₂, hsgn.1] at hx₁
    exact mul_ne_zero hq.ne' hsgn.2 (by linarith only [hx₁])
  · -- Adjacent sides: both coordinates of `x` and `y` agree.
    have h₁ := hx₁.trans hy₁.symm; have h₂ := hx₂.trans hy₂.symm
    rcases Nat.mod_two_eq_zero_or_one s.val with hs | hs
    · have ht : t.val % 2 = 1 := by omega
      simp only [normal, hs, ht, ↓reduceIte, one_ne_zero, AffineMap.coe_fst,
        AffineMap.coe_snd] at h₁ h₂
      exact hxy (Prod.ext h₁ h₂)
    · have ht : t.val % 2 = 0 := by omega
      simp only [normal, hs, ht, ↓reduceIte, one_ne_zero, AffineMap.coe_fst,
        AffineMap.coe_snd] at h₁ h₂
      exact hxy (Prod.ext h₂ h₁)

theorem elementary_subset_closure (o : ℝ × ℝ) (ℓ : ℕ) (z : ℤ × ℤ)
    (split : Fin 4 → Bool) (i : CellFanSlot split) :
    segment ℝ (cellFanStart o ℓ z split i) (cellFanEnd o ℓ z split i) ⊆
      closure (dyadicCell o ℓ z) := by
  intro x hx
  rw [← cellFanPolygons_cover o ℓ z split]
  apply Set.mem_iUnion.mpr
  refine ⟨i, ?_⟩
  have hr := cellFanPolygons_inter_eq o ℓ z split i i
  simp only [Set.inter_self] at hr
  rw [hr]
  exact Or.inr (subset_convexJoin_right (Set.singleton_nonempty _) hx)

private theorem same_split_side_inter_eq (o : ℝ × ℝ) (ℓ : ℕ) (z : ℤ × ℤ)
    (split split' : Fin 4 → Bool) (i : CellFanSlot split) (n : CellFanSlot split')
    (hside : i.1 = n.1) (hi : split i.1 = true) (hn : split' n.1 = true)
    (h : (segment ℝ (cellFanStart o ℓ z split i) (cellFanEnd o ℓ z split i) ∩
      segment ℝ (cellFanStart o ℓ z split' n) (cellFanEnd o ℓ z split' n)).Nontrivial) :
    segment ℝ (cellFanStart o ℓ z split i) (cellFanEnd o ℓ z split i) =
      segment ℝ (cellFanStart o ℓ z split' n) (cellFanEnd o ℓ z split' n) := by
  rcases cellFan_elementary_endpoints_cases o ℓ z split i with ⟨hm, _, _⟩ |
    ⟨_, ha, hb⟩ | ⟨_, ha, hb⟩
  · simp [hi] at hm
  all_goals rcases cellFan_elementary_endpoints_cases o ℓ z split' n with ⟨hm, _, _⟩ |
    ⟨_, hc, hd⟩ | ⟨_, hc, hd⟩
  all_goals try simp [hn] at hm
  all_goals rw [ha, hb, hc, hd, ← hside] at h ⊢
  all_goals first
    | simp [segment_midpoint_inter_segment] at h; done
    | rw [Set.inter_comm] at h; simp [segment_midpoint_inter_segment] at h

private theorem endpoints_change_mask (o : ℝ × ℝ) (ℓ : ℕ) (z : ℤ × ℤ)
    (split split' : Fin 4 → Bool) (s : Fin 4) (v : ℕ)
    (hv : v < if split s then 2 else 1) (hv' : v < if split' s then 2 else 1)
    (hs : split s = split' s) :
    cellFanStart o ℓ z split ⟨s, ⟨v, hv⟩⟩ =
        cellFanStart o ℓ z split' ⟨s, ⟨v, hv'⟩⟩ ∧
      cellFanEnd o ℓ z split ⟨s, ⟨v, hv⟩⟩ =
        cellFanEnd o ℓ z split' ⟨s, ⟨v, hv'⟩⟩ := by
  simp only [cellFanStart_eq, cellFanEnd_eq, hs, and_self]

private theorem true_slot (o : ℝ × ℝ) (ℓ : ℕ) (z : ℤ × ℤ)
    (split : Fin 4 → Bool) (s : Fin 4) (n : Fin 2) (hs : split s = true) :
    ∃ i : CellFanSlot split, i.1 = s ∧
      cellFanStart o ℓ z split i = cellFanStart o ℓ z (fun _ ↦ true) ⟨s, n⟩ ∧
      cellFanEnd o ℓ z split i = cellFanEnd o ℓ z (fun _ ↦ true) ⟨s, n⟩ := by
  have hn : n.val < if split s then 2 else 1 := by simpa [hs] using n.isLt
  exact ⟨⟨s, ⟨n.val, hn⟩⟩, rfl,
    endpoints_change_mask o ℓ z split (fun _ ↦ true) s n.val hn n.isLt hs⟩

private theorem unsplit_endpoints (o : ℝ × ℝ) (ℓ : ℕ) (z : ℤ × ℤ)
    (split : Fin 4 → Bool) (i : CellFanSlot split) (hi : split i.1 = false) :
    cellFanStart o ℓ z split i = cellFanStart o ℓ z (fun _ ↦ false) ⟨i.1, 0⟩ ∧
      cellFanEnd o ℓ z split i = cellFanEnd o ℓ z (fun _ ↦ false) ⟨i.1, 0⟩ := by
  rcases cellFan_elementary_endpoints_cases o ℓ z split i with ⟨_, ha, hb⟩ |
    ⟨hm, _, _⟩ | ⟨hm, _, _⟩
  · exact ⟨ha, hb⟩
  all_goals simp [hi] at hm

theorem whole_endpoints_ne (o : ℝ × ℝ) (ℓ : ℕ) (z : ℤ × ℤ) (s : Fin 4) :
    cellFanStart o ℓ z (fun _ ↦ false) ⟨s, 0⟩ ≠
      cellFanEnd o ℓ z (fun _ ↦ false) ⟨s, 0⟩ := by
  intro he
  have ht := tangent_start_lt_end o ℓ z (fun _ ↦ false) ⟨s, 0⟩
  rw [he] at ht
  exact (lt_irrefl _ ht)

private theorem full_midpoint_halves (o : ℝ × ℝ) (ℓ : ℕ) (z : ℤ × ℤ) (s : Fin 4) :
    let a := cellFanStart o ℓ z (fun _ ↦ false) ⟨s, 0⟩
    let b := cellFanEnd o ℓ z (fun _ ↦ false) ⟨s, 0⟩
    (cellFanStart o ℓ z (fun _ ↦ true) ⟨s, 0⟩ = a ∧
      cellFanEnd o ℓ z (fun _ ↦ true) ⟨s, 0⟩ = midpoint ℝ a b) ∧
    (cellFanStart o ℓ z (fun _ ↦ true) ⟨s, 1⟩ = midpoint ℝ a b ∧
      cellFanEnd o ℓ z (fun _ ↦ true) ⟨s, 1⟩ = b) := by
  dsimp only
  have h₀ : cellFanStart o ℓ z (fun _ ↦ true) ⟨s, 0⟩ =
      cellFanStart o ℓ z (fun _ ↦ false) ⟨s, 0⟩ := by
    change cellFanCenter o ℓ z + ((2 : ℝ) ^ ℓ / 2) •
      cellFanSideVector s (((0 : Fin 2).val : ℝ) - 1) =
      cellFanCenter o ℓ z + ((2 : ℝ) ^ ℓ / 2) • cellFanSideVector s (-1)
    norm_num
  have h₁ : cellFanEnd o ℓ z (fun _ ↦ true) ⟨s, 1⟩ =
      cellFanEnd o ℓ z (fun _ ↦ false) ⟨s, 0⟩ := by
    change cellFanCenter o ℓ z + ((2 : ℝ) ^ ℓ / 2) •
      cellFanSideVector s (((1 : Fin 2).val : ℝ)) =
      cellFanCenter o ℓ z + ((2 : ℝ) ^ ℓ / 2) • cellFanSideVector s 1
    norm_num
  have hne := whole_endpoints_ne o ℓ z s
  constructor
  · refine ⟨h₀, ?_⟩
    rcases cellFan_elementary_endpoints_cases o ℓ z (fun _ ↦ true) ⟨s, 0⟩ with
      ⟨hm, _, _⟩ | ⟨_, _, hb⟩ | ⟨_, ha, _⟩
    · simp at hm
    · exact hb
    · exact False.elim (hne ((midpoint_eq_left_iff ℝ).mp (ha.symm.trans h₀)))
  · refine ⟨?_, h₁⟩
    rcases cellFan_elementary_endpoints_cases o ℓ z (fun _ ↦ true) ⟨s, 1⟩ with
      ⟨hm, _, _⟩ | ⟨_, _, hb⟩ | ⟨_, ha, _⟩
    · simp at hm
    · exact False.elim (hne ((midpoint_eq_right_iff ℝ).mp (hb.symm.trans h₁)))
    · exact ha

private theorem equal_whole_match (o : ℝ × ℝ) (k₀ k h : ℕ)
    (Z : Finset (ℤ × ℤ)) (C : ℕ) (z w : ℤ × ℤ)
    (i : CellFanSlot (fineLayerSplitMask o k₀ k Z C z)) (t : Fin 4)
    (hop : t = i.1 + 2)
    (heq : dyadicCellSide o (fineScaleIndex k) z i.1 =
      dyadicCellSide o (fineScaleIndex h) w t) :
    ∃ n : CellFanSlot (fineLayerSplitMask o k₀ h Z C w), n.1 = t ∧
      cellFanStart o (fineScaleIndex k) z (fineLayerSplitMask o k₀ k Z C z) i =
        cellFanEnd o (fineScaleIndex h) w (fineLayerSplitMask o k₀ h Z C w) n ∧
      cellFanEnd o (fineScaleIndex k) z (fineLayerSplitMask o k₀ k Z C z) i =
        cellFanStart o (fineScaleIndex h) w (fineLayerSplitMask o k₀ h Z C w) n := by
  obtain ⟨ha, hb⟩ := endpoints_reversed o (fineScaleIndex k) (fineScaleIndex h) z w
    (fun _ ↦ false) (fun _ ↦ false) ⟨i.1, 0⟩ ⟨t, 0⟩ hop heq
  have hm : midpoint ℝ
      (cellFanStart o (fineScaleIndex k) z (fun _ ↦ false) ⟨i.1, 0⟩)
      (cellFanEnd o (fineScaleIndex k) z (fun _ ↦ false) ⟨i.1, 0⟩) =
      midpoint ℝ (cellFanStart o (fineScaleIndex h) w (fun _ ↦ false) ⟨t, 0⟩)
        (cellFanEnd o (fineScaleIndex h) w (fun _ ↦ false) ⟨t, 0⟩) := by
    rw [ha, hb, midpoint_comm]
  have hmask : fineLayerSplitMask o k₀ k Z C z i.1 =
      fineLayerSplitMask o k₀ h Z C w t := by
    classical
    unfold fineLayerSplitMask
    apply Bool.decide_congr
    constructor
    · rintro ⟨p, hp, v, hv, ε, hε⟩
      exact ⟨p, hp, v, hv, ε, hε.trans hm⟩
    · rintro ⟨p, hp, v, hv, ε, hε⟩
      exact ⟨p, hp, v, hv, ε, hε.trans hm.symm⟩
  rcases cellFan_elementary_endpoints_cases o (fineScaleIndex k) z
    (fineLayerSplitMask o k₀ k Z C z) i with ⟨hi, hi₁, hi₂⟩ |
      ⟨hi, hi₁, hi₂⟩ | ⟨hi, hi₁, hi₂⟩
  · have ht : fineLayerSplitMask o k₀ h Z C w t = false := hmask.symm.trans hi
    let n : CellFanSlot (fineLayerSplitMask o k₀ h Z C w) :=
      ⟨t, ⟨0, by simp [ht]⟩⟩
    obtain ⟨hn₁, hn₂⟩ := unsplit_endpoints o (fineScaleIndex h) w
      (fineLayerSplitMask o k₀ h Z C w) n ht
    exact ⟨n, rfl, hi₁.trans (ha.trans hn₂.symm), hi₂.trans (hb.trans hn₁.symm)⟩
  · have ht : fineLayerSplitMask o k₀ h Z C w t = true := hmask.symm.trans hi
    obtain ⟨n, hns, hn₁, hn₂⟩ := true_slot o (fineScaleIndex h) w
      (fineLayerSplitMask o k₀ h Z C w) t 1 ht
    have hf := (full_midpoint_halves o (fineScaleIndex h) w t).2
    exact ⟨n, hns, hi₁.trans (ha.trans (hn₂.trans hf.2).symm),
      hi₂.trans (hm.trans (hn₁.trans hf.1).symm)⟩
  · have ht : fineLayerSplitMask o k₀ h Z C w t = true := hmask.symm.trans hi
    obtain ⟨n, hns, hn₁, hn₂⟩ := true_slot o (fineScaleIndex h) w
      (fineLayerSplitMask o k₀ h Z C w) t 0 ht
    have hf := (full_midpoint_halves o (fineScaleIndex h) w t).1
    exact ⟨n, hns, hi₁.trans (hm.trans (hn₂.trans hf.2).symm),
      hi₂.trans (hb.trans (hn₁.trans hf.1).symm)⟩

private theorem half_whole_masks (o : ℝ × ℝ) (k₀ k h : ℕ)
    (Z : Finset (ℤ × ℤ)) (C : ℕ) (z w : ℤ × ℤ) (s t : Fin 4) (n : Fin 2)
    (hC : 2 ≤ C) (hh : 50000000 ≤ h) (hk₀ : k₀ ≤ k)
    (hz : z ∈ fineLayerIndices o k (fineScaleIndex k) Z C)
    (hw : w ∈ fineLayerIndices o h (fineScaleIndex h) Z C) (hop : t = s + 2)
    (heq : dyadicCellSide o (fineScaleIndex k) z s = segment ℝ
      (cellFanStart o (fineScaleIndex h) w (fun _ ↦ true) ⟨t, n⟩)
      (cellFanEnd o (fineScaleIndex h) w (fun _ ↦ true) ⟨t, n⟩)) :
    fineLayerSplitMask o k₀ k Z C z s = false ∧
      fineLayerSplitMask o k₀ h Z C w t = true := by
  obtain ⟨ha, hb⟩ := endpoints_reversed o (fineScaleIndex k) (fineScaleIndex h) z w
    (fun _ ↦ false) (fun _ ↦ true) ⟨s, 0⟩ ⟨t, n⟩ hop heq
  obtain ⟨ε, η, hε, hη⟩ := cellFan_unsplit_endpoints_are_corners o (fineScaleIndex k) z s
  have hcorner : ∃ e : Fin 2 × Fin 2,
      dyadicCellCorner o (fineScaleIndex k) z e = midpoint ℝ
        (cellFanStart o (fineScaleIndex h) w (fun _ ↦ false) ⟨t, 0⟩)
        (cellFanEnd o (fineScaleIndex h) w (fun _ ↦ false) ⟨t, 0⟩) := by
    rcases cellFan_elementary_endpoints_cases o (fineScaleIndex h) w
      (fun _ ↦ true) ⟨t, n⟩ with ⟨hm, _, _⟩ | ⟨_, _, hd⟩ | ⟨_, hc, _⟩
    · simp at hm
    · exact ⟨ε, hε.symm.trans (ha.trans hd)⟩
    · exact ⟨η, hη.symm.trans (hb.trans hc)⟩
  obtain ⟨e, he⟩ := hcorner
  have htrue : fineLayerSplitMask o k₀ h Z C w t = true :=
    (fineLayerSplitMask_eq_true_iff o k₀ h Z C w t).mpr ⟨k, hk₀, z, hz, e, he⟩
  obtain ⟨j, hj, hj₁, hj₂⟩ := true_slot o (fineScaleIndex h) w
    (fineLayerSplitMask o k₀ h Z C w) t n htrue
  refine ⟨?_, htrue⟩
  cases hm : fineLayerSplitMask o k₀ k Z C z s
  · rfl
  · obtain ⟨p, hp₀, v, hv, e', he'⟩ :=
      (fineLayerSplitMask_eq_true_iff o k₀ k Z C z s).mp hm
    have hseg : dyadicCellCorner o (fineScaleIndex p) v e' ∈ segment ℝ
        (cellFanStart o (fineScaleIndex h) w (fineLayerSplitMask o k₀ h Z C w) j)
        (cellFanEnd o (fineScaleIndex h) w (fineLayerSplitMask o k₀ h Z C w) j) := by
      rw [hj₁, hj₂, ← heq, he']
      exact midpoint_mem_segment (𝕜 := ℝ) _ _
    have hend := fineLayer_corner_on_elementarySide o k₀ h p Z C w v j e'
      hC hh hw hp₀ hv hseg
    have hne := whole_endpoints_ne o (fineScaleIndex k) z s
    rcases hend with hleft | hright
    · have heq' := he'.symm.trans (hleft.trans (hj₁.trans hb.symm))
      exact False.elim (hne ((midpoint_eq_right_iff ℝ).mp heq'))
    · have heq' := he'.symm.trans (hright.trans (hj₂.trans ha.symm))
      exact False.elim (hne ((midpoint_eq_left_iff ℝ).mp heq'))

private theorem facing_side (o : ℝ × ℝ) (ℓ j : ℕ) (z w : ℤ × ℤ)
    (split : Fin 4 → Bool) (i : CellFanSlot split) (s : Fin 4)
    (hI : closure (dyadicCell o ℓ z) ∩ closure (dyadicCell o j w) ⊆
      dyadicCellSide o ℓ z s)
    (hcontact : (segment ℝ (cellFanStart o ℓ z split i) (cellFanEnd o ℓ z split i) ∩
      closure (dyadicCell o j w)).Nontrivial) : i.1 = s := by
  apply nontrivial_side_inter_eq o ℓ z i.1 s
  apply hcontact.mono
  intro x hx
  exact ⟨cellFan_elementary_segment_subset_whole o ℓ z split i hx.1,
    hI ⟨elementary_subset_closure o ℓ z split i hx.1, hx.2⟩⟩

private theorem opposite_symm {s t : Fin 4} (h : t = s + 2) : s = t + 2 := by
  rw [h]
  fin_cases s <;> decide

/-- Every actual elementary segment with positive-length contact with another
actual fine cell is an elementary segment of that cell with reversed endpoints.
Both cells belong to the family at or above the starting layer; only the
reference layer needs the late-scale bound. Equal-sized split sides match on
each of their two halves. Source: area-law Section 11, lines 299–306. -/
theorem fineLayer_elementary_contact_match (o : ℝ × ℝ) (k₀ k h : ℕ)
    (Z : Finset (ℤ × ℤ)) (C : ℕ) (z w : ℤ × ℤ)
    (hC : 2 ≤ C) (hk : 50000000 ≤ k) (hk₀ : k₀ ≤ k) (hh₀ : k₀ ≤ h)
    (hz : z ∈ fineLayerIndices o k (fineScaleIndex k) Z C)
    (hw : w ∈ fineLayerIndices o h (fineScaleIndex h) Z C)
    (hne : (k, z) ≠ (h, w))
    (i : CellFanSlot (fineLayerSplitMask o k₀ k Z C z))
    (hcontact : (segment ℝ
      (cellFanStart o (fineScaleIndex k) z (fineLayerSplitMask o k₀ k Z C z) i)
      (cellFanEnd o (fineScaleIndex k) z (fineLayerSplitMask o k₀ k Z C z) i) ∩
      closure (dyadicCell o (fineScaleIndex h) w)).Nontrivial) :
    ∃ j : CellFanSlot (fineLayerSplitMask o k₀ h Z C w), j.1 = i.1 + 2 ∧
      cellFanStart o (fineScaleIndex k) z (fineLayerSplitMask o k₀ k Z C z) i =
        cellFanEnd o (fineScaleIndex h) w (fineLayerSplitMask o k₀ h Z C w) j ∧
      cellFanEnd o (fineScaleIndex k) z (fineLayerSplitMask o k₀ k Z C z) i =
        cellFanStart o (fineScaleIndex h) w (fineLayerSplitMask o k₀ h Z C w) j := by
  have hpair : (closure (dyadicCell o (fineScaleIndex k) z) ∩
      closure (dyadicCell o (fineScaleIndex h) w)).Nontrivial := hcontact.mono
    (fun x hx ↦ ⟨elementary_subset_closure o (fineScaleIndex k) z
      (fineLayerSplitMask o k₀ k Z C z) i hx.1, hx.2⟩)
  obtain ⟨s, t, hop, hcases⟩ := fineLayer_closedCell_contact o k h Z C z w
    hC hk hz hw hne hpair
  rcases hcases with ⟨_, hI, hwhole⟩ | ⟨hscale, hI, n, hhalf⟩ |
    ⟨_, hI, n, hhalf⟩
  · have hf := facing_side o (fineScaleIndex k) (fineScaleIndex h) z w
      (fineLayerSplitMask o k₀ k Z C z) i s (fun _ hx ↦ hI ▸ hx) hcontact
    have hop' : t = i.1 + 2 := by simpa only [hf] using hop
    obtain ⟨j, hj, ha, hb⟩ := equal_whole_match o k₀ k h Z C z w i t hop'
      (by simpa only [hf] using hwhole)
    exact ⟨j, hj.trans hop', ha, hb⟩
  · have hf := facing_side o (fineScaleIndex k) (fineScaleIndex h) z w
      (fineLayerSplitMask o k₀ k Z C z) i s (fun _ hx ↦ hI ▸ hx) hcontact
    have hop' : t = i.1 + 2 := by simpa only [hf] using hop
    have hkh : k ≤ h := by
      by_contra! hlt
      have hm := fineScaleIndex_mono hlt.le
      omega
    obtain ⟨hsmall, hbig⟩ := half_whole_masks o k₀ k h Z C z w s t n
      hC (hk.trans hkh) hk₀ hz hw hop hhalf
    obtain ⟨j, hj, hj₁, hj₂⟩ := true_slot o (fineScaleIndex h) w
      (fineLayerSplitMask o k₀ h Z C w) t n hbig
    obtain ⟨hi₁, hi₂⟩ := unsplit_endpoints o (fineScaleIndex k) z
      (fineLayerSplitMask o k₀ k Z C z) i (by simpa only [hf] using hsmall)
    have hseg : segment ℝ
        (cellFanStart o (fineScaleIndex k) z (fineLayerSplitMask o k₀ k Z C z) i)
        (cellFanEnd o (fineScaleIndex k) z (fineLayerSplitMask o k₀ k Z C z) i) =
        segment ℝ
          (cellFanStart o (fineScaleIndex h) w (fineLayerSplitMask o k₀ h Z C w) j)
          (cellFanEnd o (fineScaleIndex h) w (fineLayerSplitMask o k₀ h Z C w) j) := by
      rw [hi₁, hi₂, hf, hj₁, hj₂]
      exact hhalf
    exact ⟨j, hj.trans hop', endpoints_reversed o (fineScaleIndex k) (fineScaleIndex h)
      z w (fineLayerSplitMask o k₀ k Z C z) (fineLayerSplitMask o k₀ h Z C w)
      i j (hj.trans hop') hseg⟩
  · have hsub : closure (dyadicCell o (fineScaleIndex k) z) ∩
        closure (dyadicCell o (fineScaleIndex h) w) ⊆
        dyadicCellSide o (fineScaleIndex k) z s := by
      intro x hx
      have hx' : x ∈ dyadicCellSide o (fineScaleIndex h) w t := hI ▸ hx
      rw [hhalf] at hx'
      exact cellFan_elementary_segment_subset_whole o (fineScaleIndex k) z
        (fun _ ↦ true) ⟨s, n⟩ hx'
    have hf := facing_side o (fineScaleIndex k) (fineScaleIndex h) z w
      (fineLayerSplitMask o k₀ k Z C z) i s hsub hcontact
    have hop' : t = i.1 + 2 := by simpa only [hf] using hop
    obtain ⟨hsmall, hbig⟩ := half_whole_masks o k₀ h k Z C w z t s n
      hC hk hh₀ hw hz (opposite_symm hop) hhalf
    have hhalfContact : (segment ℝ
        (cellFanStart o (fineScaleIndex k) z (fineLayerSplitMask o k₀ k Z C z) i)
        (cellFanEnd o (fineScaleIndex k) z (fineLayerSplitMask o k₀ k Z C z) i) ∩
        segment ℝ (cellFanStart o (fineScaleIndex k) z (fun _ ↦ true) ⟨s, n⟩)
          (cellFanEnd o (fineScaleIndex k) z (fun _ ↦ true) ⟨s, n⟩)).Nontrivial := by
      apply hcontact.mono
      intro x hx
      have hxpair : x ∈ closure (dyadicCell o (fineScaleIndex k) z) ∩
          closure (dyadicCell o (fineScaleIndex h) w) :=
        ⟨elementary_subset_closure o (fineScaleIndex k) z
          (fineLayerSplitMask o k₀ k Z C z) i hx.1, hx.2⟩
      have hxsmall : x ∈ dyadicCellSide o (fineScaleIndex h) w t := hI ▸ hxpair
      exact ⟨hx.1, hhalf ▸ hxsmall⟩
    have hseg := same_split_side_inter_eq o (fineScaleIndex k) z
      (fineLayerSplitMask o k₀ k Z C z) (fun _ ↦ true) i ⟨s, n⟩ hf
      (by simpa only [hf] using hbig) rfl hhalfContact
    let j : CellFanSlot (fineLayerSplitMask o k₀ h Z C w) :=
      ⟨t, ⟨0, by simp [hsmall]⟩⟩
    obtain ⟨hj₁, hj₂⟩ := unsplit_endpoints o (fineScaleIndex h) w
      (fineLayerSplitMask o k₀ h Z C w) j hsmall
    have hseg' : segment ℝ
        (cellFanStart o (fineScaleIndex k) z (fineLayerSplitMask o k₀ k Z C z) i)
        (cellFanEnd o (fineScaleIndex k) z (fineLayerSplitMask o k₀ k Z C z) i) =
        segment ℝ
          (cellFanStart o (fineScaleIndex h) w (fineLayerSplitMask o k₀ h Z C w) j)
          (cellFanEnd o (fineScaleIndex h) w (fineLayerSplitMask o k₀ h Z C w) j) := by
      rw [hj₁, hj₂]
      exact hseg.trans hhalf.symm
    exact ⟨j, hop', endpoints_reversed o (fineScaleIndex k) (fineScaleIndex h)
      z w (fineLayerSplitMask o k₀ k Z C z) (fineLayerSplitMask o k₀ h Z C w)
      i j hop' hseg'⟩

end TNLean.PEPS.AreaLaw.Geometry

end ActualSideMatching

section DummyCorners

open ManyBody (closure_dyadicCell convex_closure_dyadicCell dyadicCell dyadicCellCorner
  dyadicCell_dist_le dyadicCell_subset_dyadicLayer_of_mem_fineLayerIndices dyadicNeighborhood
  dyadicNeighborhood_contact_layer_eq fineLayerIndices integerPoint occupiedCellIndices)

open ManyBody (ambientDilation)

namespace TNLean.PEPS.AreaLaw.Geometry

private theorem mesh_segment_endpoints {o : ℝ × ℝ} {q : ℝ}
    (hq : 0 < q) {a b x : ℝ × ℝ}
    (ha : a ∈ affineMesh o q) (hb : b ∈ affineMesh o q) (hx : x ∈ affineMesh o q)
    (hseg : x ∈ segment ℝ a b) (hlen : dist a b ≤ q) : x = a ∨ x = b := by
  by_contra! hne
  have hax := affineMesh_dist_ge hq ha hx hne.1.symm
  have hxb := affineMesh_dist_ge hq hx hb hne.2
  have hsum := dist_add_dist_of_mem_segment hseg
  linarith only [hq, hlen, hax, hxb, hsum]

private theorem corner_mem_fullMesh (o : ℝ × ℝ) (ℓ j : ℕ)
    (w : ℤ × ℤ) (ε : Fin 2 × Fin 2) (hℓj : ℓ ≤ j) :
    dyadicCellCorner o j w ε ∈ affineMesh o ((2 : ℝ) ^ ℓ) := by
  have hp : (2 : ℝ) ^ ℓ * (2 : ℝ) ^ (j - ℓ) = (2 : ℝ) ^ j := by
    rw [← pow_add, Nat.add_sub_of_le hℓj]
  refine ⟨((2 : ℤ) ^ (j - ℓ) * (w.1 + ε.1.val),
    (2 : ℤ) ^ (j - ℓ) * (w.2 + ε.2.val)), ?_⟩
  apply Prod.ext <;> dsimp [integerPoint, dyadicCellCorner] <;>
    push_cast <;> rw [← mul_assoc, hp]

private theorem whole_endpoints_mem_fullMesh (o : ℝ × ℝ) (ℓ : ℕ)
    (z : ℤ × ℤ) (s : Fin 4) :
    cellFanStart o ℓ z (fun _ ↦ false) ⟨s, 0⟩ ∈ affineMesh o ((2 : ℝ) ^ ℓ) ∧
      cellFanEnd o ℓ z (fun _ ↦ false) ⟨s, 0⟩ ∈ affineMesh o ((2 : ℝ) ^ ℓ) := by
  obtain ⟨ε, η, ha, hb⟩ := cellFan_unsplit_endpoints_are_corners o ℓ z s
  rw [ha, hb]
  exact ⟨corner_mem_fullMesh o ℓ ℓ z ε le_rfl,
    corner_mem_fullMesh o ℓ ℓ z η le_rfl⟩

/-- A corner of an actual coarse cell contributing to the dummy neighborhood
on a whole actual fine-cell side is a side endpoint.
Source: area-law Section 11, lines 160–191, 200–207 and 299–310. -/
theorem dyadicNeighborhood_corner_on_side (o : ℝ × ℝ) (k₀ k : ℕ)
    (Z : Finset (ℤ × ℤ)) (C : ℕ) (z w : ℤ × ℤ) (s : Fin 4)
    (ε : Fin 2 × Fin 2) (hC : 2 ≤ C) (hk : k₀ ≤ k)
    (hz : z ∈ fineLayerIndices o k (fineScaleIndex k) Z C)
    (hw : w ∈ ambientDilation (occupiedCellIndices o k₀ Z) C)
    (hside : dyadicCellCorner o k₀ w ε ∈ segment ℝ
      (cellFanStart o (fineScaleIndex k) z (fun _ ↦ false) ⟨s, 0⟩)
      (cellFanEnd o (fineScaleIndex k) z (fun _ ↦ false) ⟨s, 0⟩)) :
    dyadicCellCorner o k₀ w ε =
        cellFanStart o (fineScaleIndex k) z (fun _ ↦ false) ⟨s, 0⟩ ∨
      dyadicCellCorner o k₀ w ε =
        cellFanEnd o (fineScaleIndex k) z (fun _ ↦ false) ⟨s, 0⟩ := by
  let x := dyadicCellCorner o k₀ w ε
  have hdummyCell : dyadicCell o k₀ w ⊆ dyadicNeighborhood o k₀ Z C := by
    intro y hy
    exact Set.mem_iUnion₂.mpr ⟨w, hw, hy⟩
  have hxN := closure_mono hdummyCell (ManyBody.dyadicCellCorner_mem_closure o k₀ w ε)
  have hv := (cellFan_vertices_mem_beltCellMarks o (fineScaleIndex k) z
    (fun _ ↦ false)).2 ⟨s, 0⟩
  have ha := beltCellMarks_subset_closure_dyadicCell o (fineScaleIndex k) z hv.1
  have hb := beltCellMarks_subset_closure_dyadicCell o (fineScaleIndex k) z hv.2
  have hxCell := (convex_closure_dyadicCell o (fineScaleIndex k) z).segment_subset ha hb hside
  have hxD := closure_mono (dyadicCell_subset_dyadicLayer_of_mem_fineLayerIndices
    o k (fineScaleIndex k) Z C z (fineScaleIndex_le k) hz) hxCell
  have he := dyadicNeighborhood_contact_layer_eq o k₀ k Z C x hC hk hxN hxD
  subst k
  obtain ⟨haM, hbM⟩ := whole_endpoints_mem_fullMesh o (fineScaleIndex k₀) z s
  have hxM := corner_mem_fullMesh o (fineScaleIndex k₀) k₀ w ε (fineScaleIndex_le k₀)
  have hlen := dyadicCell_dist_le o (fineScaleIndex k₀) z z 0
    (cellFanStart o (fineScaleIndex k₀) z (fun _ ↦ false) ⟨s, 0⟩)
    (cellFanEnd o (fineScaleIndex k₀) z (fun _ ↦ false) ⟨s, 0⟩) ha hb (by simp)
  exact mesh_segment_endpoints (by positivity) haM hbM hxM hside (by simpa using hlen)

/-- A contributing dummy-cell corner on any optional elementary side segment
of an actual fine-layer cell is an endpoint of that segment.
Source: area-law Section 11, lines 160–191, 200–207 and 299–310. -/
theorem dyadicNeighborhood_corner_on_elementarySide (o : ℝ × ℝ) (k₀ k : ℕ)
    (Z : Finset (ℤ × ℤ)) (C : ℕ) (z w : ℤ × ℤ) (split : Fin 4 → Bool)
    (i : CellFanSlot split) (ε : Fin 2 × Fin 2) (hC : 2 ≤ C) (hk : k₀ ≤ k)
    (hz : z ∈ fineLayerIndices o k (fineScaleIndex k) Z C)
    (hw : w ∈ ambientDilation (occupiedCellIndices o k₀ Z) C)
    (hside : dyadicCellCorner o k₀ w ε ∈ segment ℝ
      (cellFanStart o (fineScaleIndex k) z split i)
      (cellFanEnd o (fineScaleIndex k) z split i)) :
    dyadicCellCorner o k₀ w ε = cellFanStart o (fineScaleIndex k) z split i ∨
      dyadicCellCorner o k₀ w ε = cellFanEnd o (fineScaleIndex k) z split i := by
  have hwhole := cellFan_elementary_segment_subset_whole o (fineScaleIndex k) z split i hside
  have he := dyadicNeighborhood_corner_on_side o k₀ k Z C z w i.1 ε hC hk hz hw hwhole
  rcases cellFan_elementary_endpoints_cases o (fineScaleIndex k) z split i with ⟨_, ha, hb⟩ |
    ⟨_, ha, hm⟩ | ⟨_, hm, hb⟩
  · rwa [ha, hb]
  · rw [ha, hm] at hside ⊢
    rcases he with hx | hx
    · exact Or.inl hx
    · by_cases hab : cellFanStart o (fineScaleIndex k) z (fun _ ↦ false) ⟨i.1, 0⟩ =
          cellFanEnd o (fineScaleIndex k) z (fun _ ↦ false) ⟨i.1, 0⟩
      · exact Or.inl (hx.trans hab.symm)
      · exact False.elim ((sbtw_midpoint_of_ne ℝ hab).not_swap_right
          (mem_segment_iff_wbtw.mp (hx ▸ hside)))
  · rw [hm, hb] at hside ⊢
    rcases he with hx | hx
    · by_cases hab : cellFanStart o (fineScaleIndex k) z (fun _ ↦ false) ⟨i.1, 0⟩ =
          cellFanEnd o (fineScaleIndex k) z (fun _ ↦ false) ⟨i.1, 0⟩
      · exact Or.inr (hx.trans hab)
      · exact False.elim ((sbtw_midpoint_of_ne ℝ hab).not_swap_left
          (mem_segment_iff_wbtw.mp (hx ▸ hside)))
    · exact Or.inr hx

end TNLean.PEPS.AreaLaw.Geometry

end DummyCorners
