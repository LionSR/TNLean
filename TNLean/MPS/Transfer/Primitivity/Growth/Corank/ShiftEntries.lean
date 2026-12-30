/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Transfer.Primitivity.Growth.Corank.Band
import Mathlib.LinearAlgebra.Trace

/-!
# The penultimate column of a chain

The first row of the closing letter is supported on the last two
coordinates. On its penultimate column this gives a scalar recurrence,
with a terminal value fixed by the trace.
-/
@[expose] public section

noncomputable section

open Module LinearMap

namespace MPSTensor.WordGrowth.Corank.Chain

variable {F V W Z : Type*} [Field F]
variable [AddCommGroup V] [Module F V]
variable [AddCommGroup W] [Module F W]
variable [AddCommGroup Z] [Module F Z]

variable {S T : Submodule F (End F V)} {X Y : End F V} {n N : ℕ}
variable {D : ℕ} (c : Chain S X Y D) {A H : End F V}

/-- The one column still unrestricted by the short returns. -/
def w : V := Y (c.e (D - 2))

/-- Reading coordinates after shifting. -/
theorem coord_shift {i a : ℕ} (hi : i < D) (ha : a ≤ i) (z : V) :
    c.p i ((X ^ a) z) = c.p (i - a) z := by
  suffices h : (c.p i).comp (X ^ a) = c.p (i - a) from DFunLike.congr_fun h z
  apply c.ext_maps
  intro j hj
  rw [comp_apply, c.shift, c.coord hi, c.coord (by omega : i - a < D)]
  by_cases he : i = j + a
  · rw [ite_eq_left he, ite_eq_left (by omega)]
  rw [ite_eq_right he, ite_eq_right (by omega)]

/-- The first row of the closing letter. -/
theorem closing_row (z : V) :
    c.p 0 (Y z) = c.p (D - 1) z + c.p 0 c.w * c.p (D - 2) z := by
  suffices h : (c.p 0).comp Y = c.p (D - 1) + c.p 0 c.w • c.p (D - 2) from
    DFunLike.congr_fun h z
  have hd := c.hd
  apply c.ext_maps
  intro j hj
  rw [comp_apply, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    c.coord (by omega : D - 1 < D), c.coord (by omega : D - 2 < D)]
  by_cases hj' : j + 2 < D
  · rw [c.first_close_zero hj', ite_eq_right (by omega), ite_eq_right (by omega),
      mul_zero, add_zero]
  rcases show j = D - 1 ∨ j = D - 2 by omega with rfl | rfl
  · rw [c.reset, c.coord (by omega : 0 < D), ite_eq_left rfl, ite_eq_left rfl,
      ite_eq_right (by omega), mul_zero, add_zero]
  · rw [ite_eq_right (by omega), ite_eq_left rfl, mul_one, zero_add]
    rfl

/-- Only one diagonal entry could contribute to the trace. -/
theorem terminal_zero : c.p (D - 2) c.w = 0 := by
  have hd := c.hd
  have ht := c.tr
  rw [trace_eq_matrix_trace F c.b, Matrix.trace] at ht
  let k : Fin D := ⟨D - 2, by omega⟩
  have he (i : Fin D) : ((toMatrix c.b c.b Y).diag i) = c.p i.val (Y (c.e i.val)) := by
    rw [Matrix.diag_apply, toMatrix_apply, c.basis_eq, p, dite_eq_left i.isLt,
      Basis.coord_apply]
    rfl
  rw [Fintype.sum_eq_single k, he] at ht
  · exact ht
  intro i hi
  have hn : i.val ≠ D - 2 := fun h ↦ hi (Fin.ext h)
  rw [he]
  by_cases hj : i.val + 2 < D
  · obtain ⟨a, b, hh⟩ := c.column_pair hj
    rw [hh, map_add, map_smul, map_smul, c.coord i.isLt, c.coord i.isLt,
      ite_eq_right (by omega), ite_eq_right (by omega), smul_zero, smul_zero, add_zero]
  rw [show i.val = D - 1 by omega, c.reset, c.coord (by omega : D - 1 < D),
    ite_eq_right (by omega)]

/-- Recurrence for the interior of the penultimate column. -/
theorem recurrence {j : ℕ} (hj : 2 ≤ j) (hj' : j ≤ D - 2) :
    c.p j c.w + c.p 0 c.w * c.p (j - 1) c.w = 0 := by
  have h := c.row_recursion (i := D - 1 - j) (by omega) (by omega)
  rwa [c.closing_row, c.coord_shift (by omega : D - 1 < D) (by omega),
    c.coord_shift (by omega : D - 2 < D) (by omega),
    show D - 1 - (D - 1 - j) = j by omega, show D - 2 - (D - 1 - j) = j - 1 by omega] at h

/-- A nonzero first entry forces the whole interior to vanish. -/
theorem interior_zero_of_first (h : c.p 0 c.w ≠ 0) {j : ℕ} (hj : 1 ≤ j) (hj' : j ≤ D - 2) :
    c.p j c.w = 0 := by
  induction hj' using Nat.decreasingInduction with
  | self => exact c.terminal_zero
  | of_succ j hj' ih =>
    have he := c.recurrence (j := j + 1) (by omega) hj'
    rw [ih (by omega), zero_add, Nat.add_sub_cancel] at he
    exact (mul_eq_zero.mp he).resolve_left h

/-- Entries strictly between the second and last are always zero. -/
theorem interior_zero {j : ℕ} (hj : 2 ≤ j) (hj' : j ≤ D - 2) : c.p j c.w = 0 := by
  by_cases h : c.p 0 c.w = 0
  · simpa [h] using c.recurrence hj hj'
  exact c.interior_zero_of_first h (by omega) hj'

/-- Coordinate extensionality for vectors. -/
theorem ext_coords {x y : V} (h : ∀ i < D, c.p i x = c.p i y) : x = y := by
  apply c.b.ext_elem
  intro i
  simpa only [p, dite_eq_left i.isLt, Basis.coord_apply] using h _ i.isLt

/-- Only the two lowest and the highest coordinates remain. -/
theorem penultimate :
    c.w = c.p 0 c.w • c.e 0 + c.p 1 c.w • c.e 1 + c.p (D - 1) c.w • c.e (D - 1) := by
  have hd := c.hd
  apply c.ext_coords
  intro i hi
  simp only [map_add, map_smul, c.coord hi, smul_eq_mul]
  by_cases hi0 : i = 0
  · simp [hi0, show 0 ≠ D - 1 by omega]
  by_cases hi1 : i = 1
  · simp [hi1, show 1 ≠ D - 1 by omega]
  by_cases hil : i = D - 1
  · rw [ite_eq_right hi0, ite_eq_right hi1, ite_eq_left hil, hil]
    simp
  rw [c.interior_zero (by omega : 2 ≤ i) (by omega), ite_eq_right hi0, ite_eq_right hi1,
    ite_eq_right hil]
  simp

end MPSTensor.WordGrowth.Corank.Chain
