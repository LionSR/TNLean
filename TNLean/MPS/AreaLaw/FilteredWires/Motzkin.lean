/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Channel.Schmidt.Rank
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# An exact volume minor for area-weighted coloured Motzkin wires

On a central cube, put horizontal steps below the cube, all up-steps in
the cube and the matching down-steps above it. The prescribed colours
independently label a diagonal minor on every column. Its entries may be
arbitrarily small. The argument needs only that they are nonzero.

The word and weight convention is that of Wang and Lemm,
arXiv:2612.00117v1, Section 2, restricted to balanced paths.
-/

@[expose] public section

noncomputable section

open Finset Matrix Real
open scoped Matrix

namespace TNLean.MPS.AreaLaw.FilteredWires.Motzkin

/-- A horizontal step or a coloured step, with `true` for up. -/
abbrev Letter (s : ℕ) := Option (Bool × Fin s)

variable {s R : ℕ}

/-- A colour stack recognizes exactly the legal balanced paths. -/
def accepts : List (Letter s) → List (Fin s) → Bool
  | [], stack => stack.isEmpty
  | none :: w, stack => accepts w stack
  | some (true, i) :: w, stack => accepts w (i :: stack)
  | some (false, _) :: _, [] => false
  | some (false, i) :: w, j :: stack => decide (i = j) && accepts w stack

/-- Sum of heights just before the steps. On a balanced path this equals
the area under the piecewise-linear path. -/
def area : List (Letter s) → ℕ → ℕ
  | [], _ => 0
  | none :: w, h => h + area w h
  | some (true, _) :: w, h => h + area w (h + 1)
  | some (false, _) :: w, h => h + area w (h - 1)

/-- The unnormalized coefficient. -/
def amplitude (t : ℝ) (w : List (Letter s)) : ℂ :=
  if accepts w [] then (t : ℂ) ^ area w 0 else 0

def up (i : Fin s) : Letter s := some (true, i)

def down (i : Fin s) : Letter s := some (false, i)

private theorem flat (w : List (Letter s)) (k : ℕ) :
    accepts (List.replicate k none ++ w) [] = accepts w [] := by
  induction k with
  | zero => rfl
  | succ k ih => simpa [List.replicate_succ, accepts] using ih

private theorem push (u : List (Fin s)) (w : List (Letter s)) (r : List (Fin s)) :
    accepts (u.map up ++ w) r = accepts w (u.reverse ++ r) := by
  induction u generalizing r with
  | nil => simp
  | cons i u ih =>
    rw [List.map_cons, List.cons_append, up, accepts, ih]
    simp

private theorem pop (u v : List (Fin s)) :
    accepts (u.map down) v = true ↔ v = u := by
  induction u generalizing v with
  | nil => cases v <;> simp [accepts]
  | cons i u ih =>
    cases v with
    | nil => simp [down, accepts]
    | cons j v =>
      rw [List.map_cons, down, accepts, Bool.and_eq_true, decide_eq_true_eq, ih]
      simp [eq_comm]

/-- The suffix coordinate is indexed from the top of the box downwards. -/
def word (x y z : Fin R → Letter s) :=
  List.ofFn y ++ (List.ofFn x ++ (List.ofFn z).reverse)

theorem matched (u v : Fin R → Fin s) :
    accepts (word (up ∘ u) (fun _ ↦ none) (down ∘ v)) [] = true ↔ u = v := by
  rw [word, List.ofFn_const, flat, ← List.map_ofFn, ← List.map_ofFn,
    ← List.map_reverse, push, List.append_nil, pop]
  exact List.reverse_injective.eq_iff.trans List.ofFn_injective.eq_iff

/-- All the colours in the cube. -/
abbrev Colours (R s : ℕ) := Fin (R ^ 2) → Fin R → Fin s

/-- A slab of height `R` on the columns meeting the cube. -/
abbrev Slab (R s : ℕ) := Fin (R ^ 2) → Fin R → Letter s

/-- The two exterior slabs and all wires missing the cube. -/
abbrev Outside (R s : ℕ) (B : Type*) := Slab R s × Slab R s × B

variable {B : Type*}

/-- The product of area-weighted wires and an arbitrary nonzero spectator
state `f` on the columns missing the cube. -/
def array (R s : ℕ) (t : ℝ) (f : B → ℂ) : Slab R s × Outside R s B → ℂ :=
  fun p ↦ f p.2.2.2 * ∏ j, amplitude t (word (p.1 j) (p.2.1 j) (p.2.2.1 j))

def row (u : Colours R s) : Slab R s := fun j ↦ up ∘ u j

def col (z : B) (v : Colours R s) : Outside R s B :=
  (fun _ _ ↦ none, fun j ↦ down ∘ v j, z)

theorem minor_entry {t : ℝ} (ht : 0 < t) {f : B → ℂ} {z : B} (hz : f z ≠ 0)
    (u v : Colours R s) :
    array R s t f (row u, col z v) ≠ 0 ↔ u = v := by
  simp only [array, row, col, mul_ne_zero_iff, prod_ne_zero_iff,
    mem_univ, forall_const]
  rw [and_iff_right hz, funext_iff]
  refine forall_congr' fun j ↦ ?_
  simp only [amplitude, matched]
  split
  · exact iff_of_true (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr ht.ne')) (by assumption)
  · simp [*]

theorem card_colours (R s : ℕ) : Fintype.card (Colours R s) = s ^ (R ^ 3) := by
  simp only [Colours, Fintype.card_fun, Fintype.card_fin, ← pow_mul]
  congr 1
  ring

/-- Exact rank lower bound from the diagonal minor, at any nonzero weight. -/
theorem rank_array [Finite B] (R s : ℕ) {t : ℝ} (ht : 0 < t) {f : B → ℂ}
    {z : B} (hz : f z ≠ 0) : s ^ (R ^ 3) ≤ schmidtRank (array R s t f) := by
  classical
  let A := schmidtCoeffMatrix (array R s t f)
  let a := fun u ↦ array R s t f (row u, col z u)
  have he : A.submatrix row (col z) = diagonal a := by
    ext u v
    rw [submatrix_apply, diagonal_apply]
    split
    · subst v; rfl
    · rename_i h
      exact not_ne_iff.mp (mt (minor_entry ht hz u v).mp h)
  have hr := rank_submatrix_le_of_finite_width A row (col z)
  have hn (u) : a u ≠ 0 := (minor_entry ht hz u u).mpr rfl
  rw [he, rank_diagonal, Fintype.card_subtype, filter_true_of_mem (fun u _ ↦ hn u),
    card_univ, card_colours] at hr
  exact hr

/-- Lower rank bound by applying the inverse to the filtered state. -/
theorem log_rank_inverse {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (v : m × n → ℂ) {a : ℂ} (ha : a ≠ 0)
    {K J : Matrix (m × n) (m × n) ℂ} (hinv : J * K = 1)
    {rs : ℕ} (hrs : 0 < rs) (h : rs ≤ schmidtRank v)
    {cost : ℝ} (hj : (J.operatorSchmidtRank : ℝ) ≤ exp cost) :
    log rs - cost ≤ log (schmidtRank (a • (K *ᵥ v)) : ℝ) := by
  have he : schmidtRank (a • v) = schmidtRank v := by
    change (a • schmidtCoeffMatrix v).rank = _
    exact rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero ha)
  have hi := schmidtRank_mulVec_le J (a • (K *ᵥ v))
  rw [mulVec_smul, mulVec_mulVec, hinv, one_mulVec, he] at hi
  have hh : (rs : ℝ) ≤ (J.operatorSchmidtRank : ℝ) * schmidtRank (a • (K *ᵥ v)) := by
    exact_mod_cast h.trans hi
  have hh' := hh.trans (mul_le_mul_of_nonneg_right hj (Nat.cast_nonneg _))
  have hr : 0 < (rs : ℝ) := Nat.cast_pos.mpr hrs
  have hv := pos_of_mul_pos_right (hr.trans_le hh') (exp_pos _).le
  have hl := log_le_log hr hh'
  rw [log_mul (exp_pos _).ne' hv.ne', log_exp] at hl
  linarith

open scoped Classical in
/-- A filter with an inverse of surface-bounded operator Schmidt rank
preserves the volume lower bound up to the surface cost. The scalar `a`
may include normalization. Neither weak filtering nor a gap is needed
for the algebraic rank obstruction. -/
theorem filtered_log_rank [Fintype B] {s R : ℕ} (hs : 2 ≤ s)
    {t : ℝ} (ht : 0 < t) {f : B → ℂ} {z : B} (hz : f z ≠ 0)
    {a : ℂ} (ha : a ≠ 0)
    {K J : Matrix (Slab R s × Outside R s B) (Slab R s × Outside R s B) ℂ}
    (hinv : J * K = 1) {C : ℝ} (hj : (J.operatorSchmidtRank : ℝ) ≤ exp (C * R ^ 2)) :
    (R : ℝ) ^ 3 * log s - C * R ^ 2 ≤ log (schmidtRank (a • (K *ᵥ array R s t f)) : ℝ) := by
  have h := log_rank_inverse _ ha hinv (pow_pos (by omega : 0 < s) _)
    (rank_array R s ht hz) hj
  simpa only [Nat.cast_pow, log_pow] using h

end TNLean.MPS.AreaLaw.FilteredWires.Motzkin

end
