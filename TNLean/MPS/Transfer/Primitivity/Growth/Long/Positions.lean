/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Transfer.Primitivity.Growth.Long.SquareZero
import TNLean.MPS.Transfer.Primitivity.Growth.Regular.Symmetry
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.LinearAlgebra.Trace

/-!
# Translates of a relative letter

Position `i` in the divided word corresponds to a letter with `i`
reference factors on its right. Its image avoids its kernel, and
every position has the same rank.
-/

@[expose] public section

noncomputable section

open Module LinearMap

namespace MPSTensor.WordGrowth.Long

variable {F V W Z : Type*} [Field F]
variable [AddCommGroup V] [Module F V] [Module.Finite F V]
variable [AddCommGroup W] [Module F W]
variable [AddCommGroup Z] [Module F Z]

variable {S T : Submodule F (End F V)} {X Y : End F V} {n N : ℕ}

open Regular Pencil

variable {B : (End F V)ˣ} {D i j k m : ℕ}

section
omit [Module.Finite F V]

/-- A relative letter translated by `i` positions. -/
def atPos (B : (End F V)ˣ) (X : End F V) (i : ℕ) : End F V :=
  (turn B ^ i) X

/-- The rightmost position. -/
theorem atPos_zero (B : (End F V)ˣ) (X : End F V) : atPos B X 0 = X := by
  rw [atPos, pow_zero, one_apply_eq_self]

/-- Simultaneous translation of positions. -/
theorem atPos_add (B : (End F V)ˣ) (X : End F V) (i j : ℕ) :
    atPos B X (i + j) = (turn B ^ i) (atPos B X j) := by
  rw [atPos, pow_add, mul_apply_eq_comp]; rfl

/-- Translation is multiplicative. -/
theorem translate_mul (B : (End F V)ˣ) (i : ℕ) (X Y : End F V) :
    (turn B ^ i) (X * Y) = (turn B ^ i) X * (turn B ^ i) Y := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ', mul_apply_eq_comp, ih, turn_mul]; rfl

/-- A product of two letters only depends on their distance up to
simultaneous conjugation. -/
theorem pair_add (B : (End F V)ˣ) (X : End F V) (i j : ℕ) :
    atPos B X (i + j) * atPos B X i = (turn B ^ i) (atPos B X j * X) := by
  rw [atPos_add, translate_mul]; rfl

/-- Restore the reference power on the left. -/
theorem atPos_slide (B : (End F V)ˣ) (X : End F V) (i : ℕ) :
    B.val ^ i * atPos B X i = X * B.val ^ i := slide B i X

/-- Applying a translated letter amounts to observing the reference
iterate in the translated coordinates. -/
theorem atPos_apply (B : (End F V)ˣ) (X : End F V) (i : ℕ) (v : V) :
    (B.val ^ i) (atPos B X i v) = X ((B.val ^ i) v) :=
  LinearMap.congr_fun (atPos_slide B X i) v

/-- Rank is unchanged by translation. -/
theorem atPos_rank (B : (End F V)ˣ) (X : End F V) (i : ℕ) :
    finrank F (range (atPos B X i)) = finrank F (range X) := by
  rw [← rank_mul_unit (B.isUnit.pow i) (atPos B X i), atPos_slide]
  change finrank F (range (X.comp (B.val ^ i))) = _
  rw [range_comp, range_eq_top.mpr ((End.isUnit_iff _).mp (B.isUnit.pow i)).2, Submodule.map_top]

end

namespace Pair

variable (p : Pair S B X D N)
include p

/-- The trace obstruction encoded in the pair makes the companion
power proper. -/
theorem failure [CharZero F] : Failure S D N := by
  refine ⟨p.dim, le_trans (by decide) p.pos, p.active, p.full, ?_⟩
  intro he
  have hz := mem_ker.mp (p.vanish (show 1 ∈ S ^ (D * (D - 1) + 1) by
    rw [he]; exact Submodule.mem_top))
  rw [trace_one, ← p.dim, Nat.cast_eq_zero] at hz
  have := p.pos
  omega

/-- Each translate has trivial intersection of kernel and image. -/
theorem transverse [CharZero F] (i : ℕ) : Disjoint (range (atPos B X i)) (ker (atPos B X i)) := by
  refine Submodule.disjoint_def.mpr fun w hw hk ↦ ?_
  apply (End.isUnit_iff (B.val ^ i)).mp (B.isUnit.pow i) |>.1
  rw [map_zero]
  apply zero_of_relative_defect p.failure.two p.active p.full (by rw [p.dim])
    p.failure.proper (mem_one.mp p.mem) p.letter B.isUnit
  · rw [mul_apply_eq_comp, ← atPos_apply, mem_ker.mp hk, map_zero, map_zero]
  obtain ⟨u, rfl⟩ := hw
  exact ⟨(B.val ^ i) u, by rw [mul_apply_eq_comp, atPos_apply]⟩

omit [Module.Finite F V] in
/-- The first two adjacent copies have zero product. -/
theorem adjacent : atPos B X 1 * X = 0 := by
  apply (B.isUnit.pow 2).mul_left_cancel
  rw [mul_zero, show 2 = 1 + 1 from rfl, pow_succ', ← mul_assoc, mul_assoc B.val
    (B.val ^ 1), atPos_slide, pow_one]
  simpa only [mul_assoc] using p.square

end Pair

end MPSTensor.WordGrowth.Long
