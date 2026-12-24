/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.AreaLaw.BirthRegions.Stars.RepairStarModel

/-!
# The eight wedges about a child of a removal square

Let a parent at `v` have removal half-side `d > 0`, and let `c = v + d e` be a
child, `e ∈ {-1, 0, 1}²`. In the open square of half-side `d / 2` about `c`,
every wedge of the fan at `c` lies in one wedge of the parent fan at `v` and
lies either inside the removal square `v + [-d, d]²` or outside its interior.

Number the slots `0, …, 7` along the perimeter. A noncentral child lies on the
final ray of the parent slot `k`. Writing `r = t - k (mod 8)` for a child
slot `t`, the parent slot is `k + 1` for `r ∈ {1, 2, 3, 4}` and `k` otherwise;
the child wedge lies inside the square for `r ∈ {3, 4, 5, 6}` at a side
midpoint and for `r ∈ {4, 5}` at a corner. At the center all child wedges lie
inside, in the parent wedge of the same slot.

Source: OpenAI, *A two-dimensional area law from a global spectral gap*,
September 24, 2026, Section 11, `geometry:repair-induction`, lines 497–514.
Source revision: `openai/math@adc7f1241b42e322a6451854ab7e4b4c146bf78a`.
Written from the manuscript; no upstream Lean text is reused.
-/

@[expose] public section

noncomputable section

namespace TNLean.PEPS.AreaLaw.Geometry

/-- The slot at perimeter position `n mod 8`.
Auxiliary to area-law Section 11, lines 506–514. -/
def repairSlotOfCode (n : ℕ) : RepairFanSlot :=
  ⟨⟨n % 8 / 2, by omega⟩, ⟨n % 2, by simp [repairFanSplit]; omega⟩⟩

theorem repairSlotCode_slotOfCode (n : ℕ) : repairSlotCode (repairSlotOfCode n) = n % 8 := by
  simp only [repairSlotCode, repairSlotOfCode]
  omega

theorem repairSlotOfCode_code (s : RepairFanSlot) : repairSlotOfCode (repairSlotCode s) = s := by
  apply repairSlotCode_injective
  rw [repairSlotCode_slotOfCode, Nat.mod_eq_of_lt (repairSlotCode_lt s)]

theorem repairSlotOfCode_mod (n : ℕ) : repairSlotOfCode (n % 8) = repairSlotOfCode n := by
  apply repairSlotCode_injective
  rw [repairSlotCode_slotOfCode, repairSlotCode_slotOfCode, Nat.mod_mod]

theorem cellFanNext_repairSlotOfCode (n : ℕ) :
    cellFanNext (repairSlotOfCode n) = repairSlotOfCode (n + 1) := by
  apply repairSlotCode_injective
  rw [repairSlotCode_next, repairSlotCode_slotOfCode, repairSlotCode_slotOfCode]
  omega

theorem repairSlotOfCode_snd_val (n : ℕ) : ((repairSlotOfCode n).2 : ℕ) = n % 2 :=
  rfl

theorem repairSlotOfCode_fst (n : ℕ) : (repairSlotOfCode n).1 = ⟨n % 8 / 2, by omega⟩ :=
  rfl

/-- The initial directions of the slots, in perimeter order.
Auxiliary to area-law Section 11, lines 506–514. -/
def repairStartTable (n : ℕ) : ℝ × ℝ :=
  match n % 8 with
  | 0 => (1, -1)
  | 1 => (1, 0)
  | 2 => (1, 1)
  | 3 => (0, 1)
  | 4 => (-1, 1)
  | 5 => (-1, 0)
  | 6 => (-1, -1)
  | _ => (0, -1)

theorem repairFanStart_slotOfCode (n : ℕ) :
    repairFanStart (repairSlotOfCode n) = repairStartTable n := by
  have key : ∀ k : Fin 8, repairFanStart (repairSlotOfCode k.val) = repairStartTable k.val := by
    intro k
    rw [repairFanStart_eq, repairSlotOfCode_snd_val, repairSlotOfCode_fst]
    fin_cases k <;> norm_num [cellFanSideVector, repairStartTable]
  have ht : repairStartTable n = repairStartTable (n % 8) := by
    simp only [repairStartTable, Nat.mod_mod]
  rw [← repairSlotOfCode_mod, ht]
  exact key ⟨n % 8, Nat.mod_lt _ (by norm_num)⟩

theorem repairFanDirection_slotOfCode (n : ℕ) :
    repairFanDirection (repairSlotOfCode n) = repairStartTable (n + 1) := by
  rw [← repairFanStart_next, cellFanNext_repairSlotOfCode, repairFanStart_slotOfCode]

/-- The perimeter position of the parent slot whose final ray contains the
child with the given offset; the central child is assigned position zero.
Auxiliary to area-law Section 11, lines 506–514. -/
def repairChildRayCode : Fin 3 × Fin 3 → ℕ
  | (2, 1) => 0
  | (2, 2) => 1
  | (1, 2) => 2
  | (0, 2) => 3
  | (0, 1) => 4
  | (0, 0) => 5
  | (1, 0) => 6
  | (2, 0) => 7
  | _ => 0

/-- Whether the child wedge at perimeter position `n` lies inside the removal
square of the parent.
Source: area-law Section 11, `geometry:repair-induction`, lines 497–514. -/
def repairChildInside (e : Fin 3 × Fin 3) (n : ℕ) : Bool :=
  if e = (1, 1) then true
  else if repairChildRayCode e % 2 = 0 then
    decide (3 ≤ (n + 8 - repairChildRayCode e) % 8 ∧ (n + 8 - repairChildRayCode e) % 8 ≤ 6)
  else decide (4 ≤ (n + 8 - repairChildRayCode e) % 8 ∧ (n + 8 - repairChildRayCode e) % 8 ≤ 5)

/-- The perimeter position of the parent wedge containing the child wedge at
perimeter position `n`.
Source: area-law Section 11, `geometry:repair-induction`, lines 497–514. -/
def repairChildParentCode (e : Fin 3 × Fin 3) (n : ℕ) : ℕ :=
  if e = (1, 1) then n % 8
  else if 1 ≤ (n + 8 - repairChildRayCode e) % 8 ∧ (n + 8 - repairChildRayCode e) % 8 ≤ 4 then
    repairChildRayCode e + 1
  else repairChildRayCode e

/-- Consecutive child wedges of the same kind lie in the same or in
adjacent parent wedges.
Auxiliary to area-law Section 11, lines 497–514. -/
theorem repairChildParentCode_succ_of_inside_eq (e : Fin 3 × Fin 3) (m : Fin 8)
    (h : repairChildInside e ((m.val + 1) % 8) = repairChildInside e m.val) :
    repairChildParentCode e ((m.val + 1) % 8) % 8 = repairChildParentCode e m.val % 8 ∨
      repairChildParentCode e ((m.val + 1) % 8) % 8 = (repairChildParentCode e m.val + 1) % 8 ∨
      repairChildParentCode e m.val % 8 = (repairChildParentCode e ((m.val + 1) % 8) + 1) % 8 := by
  revert h
  revert m
  revert e
  decide

/-- Consecutive child wedges of different kinds lie in the same parent wedge.
Auxiliary to area-law Section 11, lines 497–514. -/
theorem repairChildParentCode_succ_of_inside_ne (e : Fin 3 × Fin 3) (m : Fin 8)
    (h : repairChildInside e ((m.val + 1) % 8) ≠ repairChildInside e m.val) :
    repairChildParentCode e ((m.val + 1) % 8) % 8 = repairChildParentCode e m.val % 8 := by
  revert h
  revert m
  revert e
  decide

/-- The wedges about a child in its open square of half-side `d/2`: each lies
in its parent wedge, and lies in the removal square or outside its interior
according to its kind. Here `y = x - v` and `x - c = y - d e`.
Source: area-law Section 11, `geometry:repair-induction`, lines 497–514. -/
def IsRepairChildConeCompatible (e : Fin 3 × Fin 3) (m : ℕ) (d : ℝ) (y : ℝ × ℝ) : Prop :=
  (y - d • repairChildOffset e ∈ repairFanCone (repairSlotOfCode m) →
      y ∈ repairFanCone (repairSlotOfCode (repairChildParentCode e m))) ∧
    (y - d • repairChildOffset e ∈ repairFanOpenCone (repairSlotOfCode m) →
      y ∈ repairFanOpenCone (repairSlotOfCode (repairChildParentCode e m))) ∧
    (repairChildInside e m = true →
      y - d • repairChildOffset e ∈ repairFanCone (repairSlotOfCode m) → ‖y‖ ≤ d) ∧
    (repairChildInside e m = true →
      y - d • repairChildOffset e ∈ repairFanOpenCone (repairSlotOfCode m) → ‖y‖ < d) ∧
    (repairChildInside e m = false →
      y - d • repairChildOffset e ∈ repairFanCone (repairSlotOfCode m) → ¬‖y‖ < d) ∧
    (repairChildInside e m = false →
      y - d • repairChildOffset e ∈ repairFanOpenCone (repairSlotOfCode m) → ¬‖y‖ ≤ d)

/-- The initial directions of the slots as integer vectors. -/
private def repairStartIntTable (n : ℕ) : ℤ × ℤ :=
  match n % 8 with
  | 0 => (1, -1)
  | 1 => (1, 0)
  | 2 => (1, 1)
  | 3 => (0, 1)
  | 4 => (-1, 1)
  | 5 => (-1, 0)
  | 6 => (-1, -1)
  | _ => (0, -1)

private theorem repairStartTable_eq_cast (n : ℕ) :
    repairStartTable n = (((repairStartIntTable n).1 : ℝ), ((repairStartIntTable n).2 : ℝ)) := by
  simp only [repairStartTable, repairStartIntTable]
  split <;> simp only [Int.cast_one, Int.cast_zero, Int.cast_neg]

/-- The values of the linear form `p y₁ + q y₂ + r d`, up to positive factors, at the
three vertices `d f`, `d f + (d / 2) a` and `d f + (d / 2) b`. -/
private def vertexValues (f a b : ℤ × ℤ) (p q r : ℤ) : ℤ × ℤ × ℤ :=
  let v := p * f.1 + q * f.2 + r
  (v, 2 * v + (p * a.1 + q * a.2), 2 * v + (p * b.1 + q * b.2))

/-- The linear form is nonnegative at the three vertices. -/
private def VertexNonneg (f a b : ℤ × ℤ) (p q r : ℤ) : Prop :=
  0 ≤ (vertexValues f a b p q r).1 ∧ 0 ≤ (vertexValues f a b p q r).2.1 ∧
    0 ≤ (vertexValues f a b p q r).2.2 ∧
    0 < (vertexValues f a b p q r).1 + (vertexValues f a b p q r).2.1 +
      (vertexValues f a b p q r).2.2

private instance (f a b : ℤ × ℤ) (p q r : ℤ) : Decidable (VertexNonneg f a b p q r) := by
  unfold VertexNonneg; infer_instance

/-- Consecutive integer directions: unit determinant, and a unit coordinate step. -/
private def ConsecutiveDirections (a b : ℤ × ℤ) : Prop :=
  a.1 * b.2 - a.2 * b.1 = 1 ∧ ((b.1 = a.1 ∧ (b.2 = a.2 + 1 ∨ b.2 = a.2 - 1)) ∨
    (b.2 = a.2 ∧ (b.1 = a.1 + 1 ∨ b.1 = a.1 - 1)))

private instance (a b : ℤ × ℤ) : Decidable (ConsecutiveDirections a b) := by
  unfold ConsecutiveDirections; infer_instance

section LinearForm

variable {f a b : ℤ × ℤ} {d : ℝ} {u : ℝ × ℝ}

/-- The coordinate sum of a point in the cone of two consecutive directions is one of
its signed coordinates, hence is less than its norm bound. -/
private theorem cone_coordinates_add_lt (hab : ConsecutiveDirections a b)
    (hu : ‖u‖ < d / 2) :
    ((a.1 : ℝ) * u.2 - a.2 * u.1) + (u.1 * b.2 - u.2 * b.1) < d / 2 := by
  rw [Prod.norm_def, max_lt_iff, Real.norm_eq_abs, Real.norm_eq_abs, abs_lt, abs_lt] at hu
  obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := hu
  obtain ⟨-, ⟨hb₁, hb₂ | hb₂⟩ | ⟨hb₂, hb₁ | hb₁⟩⟩ := hab <;> rw [hb₁, hb₂] <;>
    push_cast <;> linarith only [h₁, h₂, h₃, h₄]

/-- The barycentric form of a linear form on the triangle cut out of a cone. -/
private theorem linearForm_eq (hab : ConsecutiveDirections a b) (p q r : ℤ) :
    (p : ℝ) * (d * f.1 + u.1) + q * (d * f.2 + u.2) + r * d =
      2 * ((vertexValues f a b p q r).1 : ℝ) *
          (d / 2 - (((a.1 : ℝ) * u.2 - a.2 * u.1) + (u.1 * b.2 - u.2 * b.1))) +
        (vertexValues f a b p q r).2.1 * (u.1 * b.2 - u.2 * b.1) +
        (vertexValues f a b p q r).2.2 * ((a.1 : ℝ) * u.2 - a.2 * u.1) := by
  have hdet : (a.1 : ℝ) * b.2 - a.2 * b.1 = 1 := by exact_mod_cast hab.1
  simp only [vertexValues]
  push_cast
  linear_combination (-(p : ℝ) * u.1 - q * u.2) * hdet

private theorem linearForm_nonneg (hab : ConsecutiveDirections a b) {p q r : ℤ}
    (hv : VertexNonneg f a b p q r) (hu : ‖u‖ < d / 2)
    (hc₁ : 0 ≤ (a.1 : ℝ) * u.2 - a.2 * u.1) (hc₂ : 0 ≤ u.1 * b.2 - u.2 * b.1) :
    0 ≤ (p : ℝ) * (d * f.1 + u.1) + q * (d * f.2 + u.2) + r * d := by
  obtain ⟨h₀, h₁, h₂, -⟩ := hv
  rw [linearForm_eq hab]
  exact add_nonneg (add_nonneg
    (mul_nonneg (mul_nonneg zero_le_two (by exact_mod_cast h₀))
      (sub_nonneg.2 (cone_coordinates_add_lt hab hu).le))
    (mul_nonneg (by exact_mod_cast h₁) hc₂)) (mul_nonneg (by exact_mod_cast h₂) hc₁)

private theorem linearForm_pos (hab : ConsecutiveDirections a b) {p q r : ℤ}
    (hv : VertexNonneg f a b p q r) (hu : ‖u‖ < d / 2)
    (hc₁ : 0 < (a.1 : ℝ) * u.2 - a.2 * u.1) (hc₂ : 0 < u.1 * b.2 - u.2 * b.1) :
    0 < (p : ℝ) * (d * f.1 + u.1) + q * (d * f.2 + u.2) + r * d := by
  obtain ⟨h₀, h₁, h₂, hsum⟩ := hv
  rw [linearForm_eq hab]
  have hlt := sub_pos.2 (cone_coordinates_add_lt hab hu)
  have n₀ : (0 : ℝ) ≤ (vertexValues f a b p q r).1 := by exact_mod_cast h₀
  have n₁ : (0 : ℝ) ≤ (vertexValues f a b p q r).2.1 := by exact_mod_cast h₁
  have n₂ : (0 : ℝ) ≤ (vertexValues f a b p q r).2.2 := by exact_mod_cast h₂
  have k₀ := mul_nonneg (mul_nonneg zero_le_two n₀) hlt.le
  have k₁ := mul_nonneg n₁ hc₂.le
  have k₂ := mul_nonneg n₂ hc₁.le
  rcases h₀.lt_or_eq with h | h
  · have := mul_pos (mul_pos zero_lt_two (Int.cast_pos (R := ℝ).2 h)) hlt
    exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg this k₁) k₂
  rcases h₁.lt_or_eq with h' | h'
  · have := mul_pos (Int.cast_pos (R := ℝ).2 h') hc₂
    exact add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos k₀ this) k₂
  · have h'' : 0 < (vertexValues f a b p q r).2.2 := by omega
    exact add_pos_of_nonneg_of_pos (add_nonneg k₀ k₁)
      (mul_pos (Int.cast_pos (R := ℝ).2 h'') hc₁)

end LinearForm

/-- The integer offset of a child of the `3 × 3` subdivision. -/
private def repairChildIntOffset (e : Fin 3 × Fin 3) : ℤ × ℤ :=
  ((e.1.val : ℤ) - 1, (e.2.val : ℤ) - 1)

/-- The vertex conditions behind the six child-wedge facts. -/
private def RepairChildVertexConditions (e : Fin 3 × Fin 3) (m : ℕ) : Prop :=
  let f := repairChildIntOffset e
  let a := repairStartIntTable m
  let b := repairStartIntTable (m + 1)
  let s := repairStartIntTable (repairChildParentCode e m)
  let t := repairStartIntTable (repairChildParentCode e m + 1)
  ConsecutiveDirections a b ∧ VertexNonneg f a b (-s.2) s.1 0 ∧ VertexNonneg f a b t.2 (-t.1) 0 ∧
    (repairChildInside e m = true → VertexNonneg f a b 1 0 1 ∧ VertexNonneg f a b (-1) 0 1 ∧
      VertexNonneg f a b 0 1 1 ∧ VertexNonneg f a b 0 (-1) 1) ∧
    (repairChildInside e m = false → VertexNonneg f a b 1 0 (-1) ∨
      VertexNonneg f a b (-1) 0 (-1) ∨ VertexNonneg f a b 0 1 (-1) ∨
      VertexNonneg f a b 0 (-1) (-1))

private instance (e : Fin 3 × Fin 3) (m : ℕ) : Decidable (RepairChildVertexConditions e m) := by
  unfold RepairChildVertexConditions; infer_instance

private theorem repairChildVertexConditions_holds :
    ∀ (e : Fin 3 × Fin 3) (m : Fin 8), RepairChildVertexConditions e m.val := by
  decide

/-- The child-wedge facts hold for every child, wedge and point of the open
square of half-side `d / 2` about the child.
Source: area-law Section 11, `geometry:repair-induction`, lines 497–514. -/
theorem isRepairChildConeCompatible_holds (e : Fin 3 × Fin 3) (m : Fin 8) {d : ℝ} (hd : 0 < d)
    (y : ℝ × ℝ) (hy : ‖y - d • repairChildOffset e‖ < d / 2) :
    IsRepairChildConeCompatible e m.val d y := by
  have _ := hd
  obtain ⟨hab, hs, ht, hin, hout⟩ := repairChildVertexConditions_holds e m
  set f := repairChildIntOffset e with hf
  obtain ⟨u, rfl⟩ : ∃ u, y = d • repairChildOffset e + u := ⟨_, (add_sub_cancel _ _).symm⟩
  have hoff : repairChildOffset e = ((f.1 : ℝ), (f.2 : ℝ)) := by
    simp only [repairChildOffset, hf, repairChildIntOffset]
    push_cast
    rfl
  rw [add_sub_cancel_left] at hy
  simp only [IsRepairChildConeCompatible, add_sub_cancel_left, repairFanCone, repairFanOpenCone,
    Set.mem_ofPred_eq, repairFanStart_slotOfCode, repairFanDirection_slotOfCode,
    repairStartTable_eq_cast, repairCross, hoff, Prod.norm_def, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul, max_le_iff, max_lt_iff, Real.norm_eq_abs, abs_le,
    abs_lt]
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun h ↦ ⟨?_, ?_⟩, fun hi h ↦ ?_, fun hi h ↦ ?_, fun hi h ↦ ?_,
    fun hi h ↦ ?_⟩
  · have := linearForm_nonneg hab hs hy h.1 h.2
    push_cast at this
    linarith only [this]
  · have := linearForm_nonneg hab ht hy h.1 h.2
    push_cast at this
    linarith only [this]
  · have := linearForm_pos hab hs hy h.1 h.2
    push_cast at this
    linarith only [this]
  · have := linearForm_pos hab ht hy h.1 h.2
    push_cast at this
    linarith only [this]
  · obtain ⟨h₁, h₂, h₃, h₄⟩ := hin hi
    have k₁ := linearForm_nonneg hab h₁ hy h.1 h.2
    have k₂ := linearForm_nonneg hab h₂ hy h.1 h.2
    have k₃ := linearForm_nonneg hab h₃ hy h.1 h.2
    have k₄ := linearForm_nonneg hab h₄ hy h.1 h.2
    push_cast at k₁ k₂ k₃ k₄
    exact ⟨⟨by linarith only [k₁], by linarith only [k₂]⟩, by linarith only [k₃],
      by linarith only [k₄]⟩
  · obtain ⟨h₁, h₂, h₃, h₄⟩ := hin hi
    have k₁ := linearForm_pos hab h₁ hy h.1 h.2
    have k₂ := linearForm_pos hab h₂ hy h.1 h.2
    have k₃ := linearForm_pos hab h₃ hy h.1 h.2
    have k₄ := linearForm_pos hab h₄ hy h.1 h.2
    push_cast at k₁ k₂ k₃ k₄
    exact ⟨⟨by linarith only [k₁], by linarith only [k₂]⟩, by linarith only [k₃],
      by linarith only [k₄]⟩
  · rintro ⟨⟨n₁, n₂⟩, n₃, n₄⟩
    rcases hout hi with hv | hv | hv | hv <;>
      have k := linearForm_nonneg hab hv hy h.1 h.2 <;> push_cast at k <;>
      linarith only [k, n₁, n₂, n₃, n₄]
  · rintro ⟨⟨n₁, n₂⟩, n₃, n₄⟩
    rcases hout hi with hv | hv | hv | hv <;>
      have k := linearForm_pos hab hv hy h.1 h.2 <;> push_cast at k <;>
      linarith only [k, n₁, n₂, n₃, n₄]

end TNLean.PEPS.AreaLaw.Geometry
