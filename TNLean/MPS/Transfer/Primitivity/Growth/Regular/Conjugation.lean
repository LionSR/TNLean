/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Transfer.Primitivity.Growth.Centralizer
public import Mathlib.LinearAlgebra.Trace

/-!
# Conjugation and its difference from the identity

We use the conjugation `X ↦ B⁻¹XB` to express the relative shifts of
word spaces. Its difference from the identity has the usual commutator
image. This image is closed under either multiplication by `B`.
-/

@[expose] public section

noncomputable section

open Module LinearMap

namespace MPSTensor.WordGrowth.Regular

variable {F V W Z : Type*} [Field F]
variable [AddCommGroup V] [Module F V] [Module.Finite F V]
variable [AddCommGroup W] [Module F W]
variable [AddCommGroup Z] [Module F Z]

variable {S T : Submodule F (End F V)} {X Y : End F V} {n N : ℕ}

variable (B : (End F V)ˣ)

omit [Module.Finite F V]

/-- Conjugation in the direction corresponding to appending a letter. -/
def turn : End F (End F V) :=
  (mulRight F B.val).comp (mulLeft F (B⁻¹).val)

/-- Evaluation of conjugation. -/
theorem turn_apply (X : End F V) : turn B X = (B⁻¹).val * X * B.val := rfl

/-- Iterating conjugation. -/
theorem turn_pow (n : ℕ) (X : End F V) :
    (turn B ^ n) X = (B⁻¹).val ^ n * X * B.val ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, turn_apply, ih, pow_succ' (B⁻¹).val, pow_succ B.val]
    simp only [mul_assoc]

/-- Conjugation respects products. -/
theorem turn_mul (X Y : End F V) : turn B (X * Y) = turn B X * turn B Y := by
  simp only [turn_apply, mul_assoc, Units.mul_inv_cancel_left]

/-- Undo conjugation. -/
theorem turn_inverse (X : End F V) : turn B⁻¹ (turn B X) = X := by
  simp only [turn_apply, inv_inv, mul_assoc, Units.mul_inv, mul_one, Units.mul_inv_cancel_left]

/-- Conjugation is injective. -/
theorem turn_injective : Function.Injective (turn B) :=
  Function.LeftInverse.injective (turn_inverse B)

/-- Eigenmodes of conjugation are intertwiners with scalar rescalings. -/
theorem turn_eq_smul {μ : F} : turn B X = μ • X ↔ X * B.val = μ • (B.val * X) := by
  have he : B.val * turn B X = X * B.val := by
    rw [turn_apply, ← mul_assoc, ← mul_assoc, Units.mul_inv, one_mul]
  rw [← he, ← mul_smul_comm]
  exact ⟨fun h ↦ congrArg (B.val * ·) h, fun h ↦ B.isUnit.mul_left_cancel h⟩

/-- The difference map. -/
def diff : End F (End F V) := turn B - 1

/-- Evaluation of the difference. -/
theorem diff_apply (X : End F V) : diff B X = turn B X - X := rfl

/-- A conjugation-fixed operator commutes with the unit. -/
theorem diff_eq_zero : diff B X = 0 ↔ Commute X B.val := by
  rw [diff_apply, sub_eq_zero]
  change turn B X = X ↔ X * B.val = B.val * X
  simpa only [one_smul] using (turn_eq_smul B (X := X) (μ := 1))

/-- The difference commutes with conjugation. -/
theorem diff_turn (X : End F V) : diff B (turn B X) = turn B (diff B X) := by
  rw [diff_apply, diff_apply, map_sub]

/-- The commutator image equals the difference image. -/
theorem range_diff : range (diff B) = range (sylvester (F := F) B.val B.val) := by
  apply le_antisymm
  · rintro _ ⟨Z, rfl⟩
    refine ⟨-((B⁻¹).val * Z), ?_⟩
    simp [diff_apply, turn_apply, sylvester_apply, sub_eq_add_neg, add_comm]
  rintro _ ⟨Z, rfl⟩
  refine ⟨-(B.val * Z), ?_⟩
  simp [diff_apply, turn_apply, sylvester_apply, sub_eq_add_neg, add_comm]

/-- Multiplying a difference on the left by any power of the unit
gives another difference. -/
theorem diff_mul_pow (n : ℕ) (X : End F V) :
    diff B (B.val ^ n * X) = B.val ^ n * diff B X := by
  have hh : turn B (B.val ^ n) = B.val ^ n := by
    simpa using (turn_eq_smul B (X := B.val ^ n) (μ := 1)).mpr
      (by rw [one_smul]; exact (Commute.refl B.val).pow_left n |>.eq)
  rw [diff_apply, turn_mul, hh, diff_apply, mul_sub]

/-- The transpose of conjugation under the trace pairing is the
opposite conjugation. -/
theorem trace_turn (X Y : End F V) :
    trace F V (turn B X * Y) = trace F V (X * turn B⁻¹ Y) := by
  rw [turn_apply, turn_apply, inv_inv, ← mul_assoc X, ← mul_assoc X,
    trace_mul_cycle F (X * B.val) Y (B⁻¹).val]
  simp only [mul_assoc]

end MPSTensor.WordGrowth.Regular
