/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Transfer.Primitivity.Growth.Long.Constant
import Mathlib.Algebra.CharZero.Infinite

/-!
# The first return in the original word space

Restoring the reference power gives identities that can be evaluated
against any product of linear functionals descending to the exact word
space.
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

/-- Restoring the power gives a single insertion at the specified site. -/
theorem restore_one (B : (End F V)ˣ) (X : End F V) (hi : i ≤ m) :
    B.val ^ (m + 1) * atPos B X i =
      B.val ^ (m - i) * (B.val * X) * B.val ^ i := by
  rw [← Nat.sub_add_cancel hi, show m - i + i - i = m - i by omega,
    show m - i + i + 1 = m - i + 1 + i by omega, pow_add, mul_assoc, atPos_slide, pow_succ]
  simp only [mul_assoc]

/-- Restoring the power gives two insertions at the endpoints. -/
theorem restore_two (B : (End F V)ˣ) (X : End F V) (hi : 0 < i) :
    B.val ^ (i + 1) * (atPos B X i * X) =
      (B.val * X) * B.val ^ (i - 1) * (B.val * X) := by
  rw [← mul_assoc, restore_one B X le_rfl, Nat.sub_self, pow_zero, one_mul,
    mul_assoc (B.val * X) (B.val ^ (i - 1)), ← mul_assoc (B.val ^ (i - 1)),
    ← pow_succ, Nat.sub_add_cancel hi, mul_assoc]

end

namespace First

variable (h : First S B X D N m)
include h

omit [Module.Finite F V] in
/-- Two insertions at a smaller positive distance give the zero word. -/
theorem short_word (hi : 0 < i) (hi' : i < m) :
    (B.val * X) * B.val ^ (i - 1) * (B.val * X) = 0 := by
  rw [← restore_two B X hi, h.before i hi hi', mul_zero]

/-- The first return word is a combination of the reference power,
with nonzero coefficient, and the single insertions. -/
theorem relation [IsAlgClosed F] [CharZero F] :
    ∃ (a : F) (b : ℕ → F), a ≠ 0 ∧
      (B.val * X) * B.val ^ (m - 1) * (B.val * X) =
        a • B.val ^ (m + 1) +
          ∑ i ∈ Finset.range (m + 1), b i • (B.val ^ (m - i) * (B.val * X) * B.val ^ i) := by
  obtain ⟨a, b, ha, he⟩ := h.coefficients
  refine ⟨a, b, ha, ?_⟩
  rw [← restore_two B X h.pos_m, he, mul_add, mul_smul_comm, mul_one, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [mul_smul_comm, restore_one B X (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]

end First

end MPSTensor.WordGrowth.Long
