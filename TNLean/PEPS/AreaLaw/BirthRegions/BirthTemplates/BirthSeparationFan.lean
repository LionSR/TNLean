/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.AreaLaw.BirthRegions.BirthTemplates.BirthSeparationAngular
public import TNLean.PEPS.AreaLaw.BirthRegions.RepairStages.RepairReplacementRegions

/-!
# The normalized replacement fan and its exterior bound

Normalize a removal square to `Q = [-1, 1]²`. Its eight elementary triangles
`T_s` are cut out by one outer facet `o_s · x ≤ 1` and two homogeneous radial
facets. Doubling the outer level gives the triangle `2 T_s` of `[-2, 2]²`, and
adding `o_s · x ≥ 1` gives its part outside the open square `int Q`. This
*exterior trapezoid* is the local upper bound for the old regions occupying the
wedge `s` after the removal of `Q`.

All facets have integer levels and coefficients with `|a| + |b| ≤ 2`, so these
sets are quarter-sectorial at every integer point. Two triangles of distinct
slots meet at most in the center unless they are consecutive, and a triangle
meets the exterior trapezoid of a different slot at most in a perimeter mark.
Every actual fan triangle of the normalized replacement fan lies in the
corresponding half-plane triangle.

Source: OpenAI, *A two-dimensional area law from a global spectral gap*,
September 24, 2026, Section 11, replacement instructions, lines 393–417;
`geometry:repair-induction`, lines 497–514; and `geometry:birth-separation`,
lines 573–659.
Source revision: `openai/math@adc7f1241b42e322a6451854ab7e4b4c146bf78a`.
Independently formalized from the manuscript; no upstream Lean proof text is reused.
-/

@[expose] public section

noncomputable section

namespace TNLean.PEPS.AreaLaw.Geometry

/-- The outer normal and the two homogeneous radial facet normals of the
elementary triangle of slot `s` in `[-1, 1]²`. The sides are listed
counterclockwise from the right side, and each side is divided at its midpoint.
Source: area-law Section 11, lines 404–417 and 506–514. -/
def repairSlotFacets (s : RepairFanSlot) : (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ) :=
  match s.1.val, s.2.val with
  | 0, 0 => ((1, 0), (0, 1), (-1, -1))
  | 0, _ => ((1, 0), (0, -1), (-1, 1))
  | 1, 0 => ((0, 1), (-1, 0), (1, -1))
  | 1, _ => ((0, 1), (1, 0), (-1, -1))
  | 2, 0 => ((-1, 0), (0, -1), (1, 1))
  | 2, _ => ((-1, 0), (0, 1), (1, -1))
  | 3, 0 => ((0, -1), (1, 0), (-1, 1))
  | _, _ => ((0, -1), (-1, 0), (1, 1))

/-- The closed triangle of slot `s` with outer level `L`: for `L = 1` the
elementary triangle `T_s` of `[-1, 1]²`, for `L = 2` its double `2 T_s`.
Source: area-law Section 11, lines 404–417 and 573–659. -/
def repairNormTriangle (L : ℤ) (s : RepairFanSlot) : Set (ℝ × ℝ) :=
  intHalfPlane (repairSlotFacets s).1.1 (repairSlotFacets s).1.2 L ∩
    intHalfPlane (repairSlotFacets s).2.1.1 (repairSlotFacets s).2.1.2 0 ∩
    intHalfPlane (repairSlotFacets s).2.2.1 (repairSlotFacets s).2.2.2 0

/-- The part of `2 T_s` outside the open square `int Q`: the exterior bound of
the old regions in the wedge `s` after removal of `Q`.
Source: area-law Section 11, lines 398–399 and 573–659. -/
def repairExteriorTrapezoid (s : RepairFanSlot) : Set (ℝ × ℝ) :=
  repairNormTriangle 2 s ∩
    intHalfPlane (-(repairSlotFacets s).1.1) (-(repairSlotFacets s).1.2) (-1)

/-- The three inequalities of a normalized fan triangle, written out slot by slot. -/
theorem mem_repairNormTriangle_iff {L : ℤ} {s : RepairFanSlot} {x : ℝ × ℝ} :
    x ∈ repairNormTriangle L s ↔
      match s.1.val, s.2.val with
      | 0, 0 => x.1 ≤ L ∧ x.2 ≤ 0 ∧ 0 ≤ x.1 + x.2
      | 0, _ => x.1 ≤ L ∧ 0 ≤ x.2 ∧ x.2 ≤ x.1
      | 1, 0 => x.2 ≤ L ∧ 0 ≤ x.1 ∧ x.1 ≤ x.2
      | 1, _ => x.2 ≤ L ∧ x.1 ≤ 0 ∧ 0 ≤ x.1 + x.2
      | 2, 0 => -x.1 ≤ L ∧ 0 ≤ x.2 ∧ x.1 + x.2 ≤ 0
      | 2, _ => -x.1 ≤ L ∧ x.2 ≤ 0 ∧ x.1 ≤ x.2
      | 3, 0 => -x.2 ≤ L ∧ x.1 ≤ 0 ∧ x.2 ≤ x.1
      | _, _ => -x.2 ≤ L ∧ 0 ≤ x.1 ∧ x.1 + x.2 ≤ 0 := by
  rcases s with ⟨k, j⟩
  simp only [repairNormTriangle, intHalfPlane, Set.mem_inter_iff, Set.mem_ofPred_eq, and_assoc]
  fin_cases k <;> fin_cases j <;>
    simp only [repairSlotFacets, Int.cast_one, Int.cast_zero, Int.cast_neg, one_mul, zero_mul,
      neg_mul, add_zero, zero_add] <;>
    refine and_congr Iff.rfl (and_congr ?_ ?_) <;> constructor <;> intro h <;>
    linarith only [h]

/-- The outer inequality of an exterior trapezoid, written out slot by slot. -/
private theorem one_le_of_mem_repairExteriorTrapezoid {s : RepairFanSlot} {x : ℝ × ℝ}
    (hx : x ∈ repairExteriorTrapezoid s) :
    match s.1.val with
    | 0 => 1 ≤ x.1
    | 1 => 1 ≤ x.2
    | 2 => x.1 ≤ -1
    | _ => x.2 ≤ -1 := by
  obtain ⟨-, h⟩ := hx
  rcases s with ⟨k, j⟩
  simp only [intHalfPlane, Set.mem_ofPred_eq] at h
  fin_cases k <;> fin_cases j <;>
    simp only [repairSlotFacets, Int.cast_one, Int.cast_zero, Int.cast_neg, one_mul, zero_mul,
      neg_mul, add_zero, zero_add, neg_zero] at h ⊢ <;>
    linarith only [h]

private theorem repairSlotFacets_abs (s : RepairFanSlot) :
    |(repairSlotFacets s).1.1| + |(repairSlotFacets s).1.2| ≤ 2 ∧
    |(repairSlotFacets s).2.1.1| + |(repairSlotFacets s).2.1.2| ≤ 2 ∧
    |(repairSlotFacets s).2.2.1| + |(repairSlotFacets s).2.2.2| ≤ 2 := by
  rcases s with ⟨k, j⟩
  fin_cases k <;> fin_cases j <;> decide

theorem isQuarterSectorial_repairNormTriangle (L : ℤ) (s : RepairFanSlot) (i j : ℤ) :
    IsQuarterSectorial ((i : ℝ), (j : ℝ)) (repairNormTriangle L s) := by
  obtain ⟨h₁, h₂, h₃⟩ := repairSlotFacets_abs s
  exact ((isQuarterSectorial_intHalfPlane h₁ i j).inter
    (isQuarterSectorial_intHalfPlane h₂ i j)).inter (isQuarterSectorial_intHalfPlane h₃ i j)

theorem isQuarterSectorial_repairExteriorTrapezoid (s : RepairFanSlot) (i j : ℤ) :
    IsQuarterSectorial ((i : ℝ), (j : ℝ)) (repairExteriorTrapezoid s) := by
  obtain ⟨h₁, -, -⟩ := repairSlotFacets_abs s
  exact (isQuarterSectorial_repairNormTriangle 2 s i j).inter
    (isQuarterSectorial_intHalfPlane (by rwa [abs_neg, abs_neg]) i j)

theorem isClosed_intHalfPlane (a b n : ℤ) : IsClosed (intHalfPlane a b n) :=
  isClosed_le (by fun_prop) continuous_const

theorem isClosed_repairNormTriangle (L : ℤ) (s : RepairFanSlot) :
    IsClosed (repairNormTriangle L s) :=
  ((isClosed_intHalfPlane _ _ _).inter (isClosed_intHalfPlane _ _ _)).inter
    (isClosed_intHalfPlane _ _ _)

theorem isClosed_repairExteriorTrapezoid (s : RepairFanSlot) :
    IsClosed (repairExteriorTrapezoid s) :=
  (isClosed_repairNormTriangle 2 s).inter (isClosed_intHalfPlane _ _ _)

/-- The triangle with outer level `L ≥ 0` lies in the closed square of
half-side `L`. -/
theorem norm_le_of_mem_repairNormTriangle {L : ℤ} {s : RepairFanSlot} {x : ℝ × ℝ}
    (hx : x ∈ repairNormTriangle L s) : ‖x‖ ≤ L := by
  rw [mem_repairNormTriangle_iff] at hx
  rcases s with ⟨k, j⟩
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_le_iff, abs_le, abs_le]
  fin_cases k <;> fin_cases j <;> simp only at hx <;> obtain ⟨h₁, h₂, h₃⟩ := hx <;>
    exact ⟨⟨by linarith only [h₁, h₂, h₃], by linarith only [h₁, h₂, h₃]⟩,
      by linarith only [h₁, h₂, h₃], by linarith only [h₁, h₂, h₃]⟩

theorem isCompact_repairNormTriangle (L : ℤ) (s : RepairFanSlot) :
    IsCompact (repairNormTriangle L s) :=
  (isCompact_closedBall (0 : ℝ × ℝ) L).of_isClosed_subset
    (isClosed_repairNormTriangle L s) fun _ hx ↦ by
      simpa using norm_le_of_mem_repairNormTriangle hx

theorem isCompact_repairExteriorTrapezoid (s : RepairFanSlot) :
    IsCompact (repairExteriorTrapezoid s) :=
  (isCompact_repairNormTriangle 2 s).of_isClosed_subset
    (isClosed_repairExteriorTrapezoid s) Set.inter_subset_left

private theorem intPoint_of {x : ℝ × ℝ} (h₁ : x.1 = 1 ∨ x.1 = 0 ∨ x.1 = -1)
    (h₂ : x.2 = 1 ∨ x.2 = 0 ∨ x.2 = -1) :
    ∃ i j : ℤ, x = ((i : ℝ), (j : ℝ)) := by
  have hint {y : ℝ} (hy : y = 1 ∨ y = 0 ∨ y = -1) : ∃ i : ℤ, y = (i : ℝ) := by
    rcases hy with h | h | h
    · exact ⟨1, by rw [h, Int.cast_one]⟩
    · exact ⟨0, by rw [h, Int.cast_zero]⟩
    · exact ⟨-1, by rw [h, Int.cast_neg, Int.cast_one]⟩
  obtain ⟨i, hi⟩ := hint h₁
  obtain ⟨j, hj⟩ := hint h₂
  exact ⟨i, j, Prod.ext hi hj⟩

/-- **Contact with an exterior trapezoid.** A triangle of `[-1, 1]²` meets the
exterior trapezoid of a different slot only in an integer point: the common
perimeter endpoint of two consecutive wedges.
Source: area-law Section 11, `geometry:repair-induction`, lines 497–504, and
`geometry:birth-separation`, lines 616–625. -/
theorem repairNormTriangle_inter_exteriorTrapezoid {s t : RepairFanSlot} (hst : s ≠ t)
    {x : ℝ × ℝ} (hx : x ∈ repairNormTriangle 1 s) (hy : x ∈ repairExteriorTrapezoid t) :
    ∃ i j : ℤ, x = ((i : ℝ), (j : ℝ)) := by
  have g₄ := one_le_of_mem_repairExteriorTrapezoid hy
  have hy := hy.1
  rw [mem_repairNormTriangle_iff] at hx hy
  rcases s with ⟨k, a⟩
  rcases t with ⟨l, b⟩
  fin_cases k <;> fin_cases a <;> simp only [Int.cast_one] at hx <;>
    obtain ⟨h₁, h₂, h₃⟩ := hx <;> fin_cases l <;> fin_cases b <;>
    first
    | exact absurd rfl hst
    | (simp only at hy g₄
       obtain ⟨-, g₂, g₃⟩ := hy
       first
       | (exfalso; linarith only [h₁, h₂, h₃, g₂, g₃, g₄])
       | (apply intPoint_of <;> first
          | (left; linarith only [h₁, h₂, h₃, g₂, g₃, g₄])
          | (right; left; linarith only [h₁, h₂, h₃, g₂, g₃, g₄])
          | (right; right; linarith only [h₁, h₂, h₃, g₂, g₃, g₄])))

/-- Two elementary fan triangles of the normalized replacement fan are
*consecutive* when an endpoint of one outer segment is the opposite endpoint
of the other. This is the adjacency of the run graph.
Source: area-law Section 11, lines 313–318 and 404–417. -/
def RepairSlotConsecutive (s t : RepairFanSlot) : Prop :=
  cellFanEnd (-1, -1) 1 (0, 0) repairFanSplit s = cellFanStart (-1, -1) 1 (0, 0) repairFanSplit t ∨
    cellFanEnd (-1, -1) 1 (0, 0) repairFanSplit t = cellFanStart (-1, -1) 1 (0, 0) repairFanSplit s

/-- The start of the outer segment of a normalized fan triangle. -/
private def repairSlotStart (s : RepairFanSlot) : ℤ × ℤ :=
  match s.1.val, s.2.val with
  | 0, 0 => (1, -1)
  | 0, _ => (1, 0)
  | 1, 0 => (1, 1)
  | 1, _ => (0, 1)
  | 2, 0 => (-1, 1)
  | 2, _ => (-1, 0)
  | 3, 0 => (-1, -1)
  | _, _ => (0, -1)

/-- The end of the outer segment of a normalized fan triangle. -/
private def repairSlotEnd (s : RepairFanSlot) : ℤ × ℤ :=
  match s.1.val, s.2.val with
  | 0, 0 => (1, 0)
  | 0, _ => (1, 1)
  | 1, 0 => (0, 1)
  | 1, _ => (-1, 1)
  | 2, 0 => (-1, 0)
  | 2, _ => (-1, -1)
  | 3, 0 => (0, -1)
  | _, _ => (1, -1)

private theorem cellFanStart_eq_repairSlotStart (s : RepairFanSlot) :
    cellFanStart (-1, -1) 1 (0, 0) repairFanSplit s =
      (((repairSlotStart s).1 : ℝ), ((repairSlotStart s).2 : ℝ)) := by
  rcases s with ⟨k, a⟩
  fin_cases k <;> fin_cases a <;>
    norm_num [cellFanStart_eq, cellFanCenter, cellFanSideVector, repairFanSplit,
      repairSlotStart]

private theorem cellFanEnd_eq_repairSlotEnd (s : RepairFanSlot) :
    cellFanEnd (-1, -1) 1 (0, 0) repairFanSplit s =
      (((repairSlotEnd s).1 : ℝ), ((repairSlotEnd s).2 : ℝ)) := by
  rcases s with ⟨k, a⟩
  fin_cases k <;> fin_cases a <;>
    norm_num [cellFanEnd_eq, cellFanCenter, cellFanSideVector, repairFanSplit, repairSlotEnd]

private theorem repairSlotConsecutive_of {s t : RepairFanSlot}
    (h : repairSlotEnd s = repairSlotStart t ∨ repairSlotEnd t = repairSlotStart s) :
    RepairSlotConsecutive s t := by
  unfold RepairSlotConsecutive
  rw [cellFanStart_eq_repairSlotStart, cellFanStart_eq_repairSlotStart,
    cellFanEnd_eq_repairSlotEnd, cellFanEnd_eq_repairSlotEnd]
  exact h.imp (fun h ↦ by rw [h]) fun h ↦ by rw [h]

/-- **Contact of nonconsecutive triangles.** Two distinct triangles of
`[-1, 1]²` that are not consecutive meet only at the center.
Source: area-law Section 11, lines 404–417 and 616–625. -/
theorem repairNormTriangle_inter_eq_zero {s t : RepairFanSlot} (hst : s ≠ t)
    (hcons : ¬ RepairSlotConsecutive s t) {x : ℝ × ℝ} (hx : x ∈ repairNormTriangle 1 s)
    (hy : x ∈ repairNormTriangle 1 t) : x = 0 := by
  replace hcons := mt repairSlotConsecutive_of hcons
  rw [mem_repairNormTriangle_iff] at hx hy
  rcases s with ⟨k, a⟩
  rcases t with ⟨l, b⟩
  fin_cases k <;> fin_cases a <;> simp only [Int.cast_one] at hx <;>
    obtain ⟨h₁, h₂, h₃⟩ := hx <;> fin_cases l <;> fin_cases b <;>
    first
    | exact absurd rfl hst
    | exact absurd (by decide) hcons
    | (simp only at hy
       obtain ⟨-, g₂, g₃⟩ := hy
       apply Prod.ext <;> simp only [Prod.fst_zero, Prod.snd_zero] <;>
         linarith only [h₂, h₃, g₂, g₃])

theorem convex_intHalfPlane (a b n : ℤ) : Convex ℝ (intHalfPlane a b n) := by
  intro x hx y hy p q hp hq hpq
  simp only [intHalfPlane, Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul] at hx hy ⊢
  have : (a : ℝ) * (p * x.1 + q * y.1) + b * (p * x.2 + q * y.2) =
      p * (a * x.1 + b * x.2) + q * (a * y.1 + b * y.2) := by ring
  have hn : (n : ℝ) = p * n + q * n := by rw [← add_mul, hpq, one_mul]
  rw [this]
  linarith [mul_le_mul_of_nonneg_left hx hp, mul_le_mul_of_nonneg_left hy hq]

theorem convex_repairNormTriangle (L : ℤ) (s : RepairFanSlot) :
    Convex ℝ (repairNormTriangle L s) :=
  ((convex_intHalfPlane _ _ _).inter (convex_intHalfPlane _ _ _)).inter
    (convex_intHalfPlane _ _ _)

/-- Every actual triangle of the normalized replacement fan lies in its
half-plane triangle.
Source: area-law Section 11, lines 404–417. -/
theorem cellFanPolygon_region_subset_repairNormTriangle (s : RepairFanSlot) :
    (cellFanPolygon (-1, -1) 1 (0, 0) repairFanSplit s).region ⊆ repairNormTriangle 1 s := by
  change convexHull ℝ {cellFanCenter (-1, -1) 1 (0, 0),
    cellFanStart (-1, -1) 1 (0, 0) repairFanSplit s,
    cellFanEnd (-1, -1) 1 (0, 0) repairFanSplit s} ⊆ _
  refine convexHull_min ?_ (convex_repairNormTriangle 1 s)
  have hcenter : cellFanCenter (-1, -1) 1 (0, 0) = 0 := by norm_num [cellFanCenter]
  rw [hcenter, cellFanStart_eq_repairSlotStart, cellFanEnd_eq_repairSlotEnd]
  rcases s with ⟨k, a⟩
  intro p hp
  rw [mem_repairNormTriangle_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  fin_cases k <;> fin_cases a <;> rcases hp with rfl | rfl | rfl <;>
    simp only [repairSlotStart, repairSlotEnd, Prod.fst_zero, Prod.snd_zero] <;> norm_num

end TNLean.PEPS.AreaLaw.Geometry
