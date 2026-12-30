/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Algebra.Kronecker.PiKronecker
import Mathlib.Data.Matrix.Basis

/-!
# Rectangular frames for an isometric inclusion

Split the larger space into the range of an isometry and its orthogonal
complement. Matrix units followed by the complementary projection give
a tight frame on the latter space. Both frame identities are explicit,
including the multiplicity factors. No basis extension is needed.

These are project lemmas for the spectrum of isometric extensions.
-/

@[expose] public section

noncomputable section

open Finset

namespace Matrix

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  {U : Matrix Y X ℂ}

/-- The two branches of the frame. The label `true` denotes the
original space. The label `false` selects the complementary space. -/
def inclusionFrame (U : Matrix Y X ℂ) : Bool → X ⊕ (X × Y) → Matrix Y X ℂ
  | true, .inl _ => U
  | false, .inr (x, y) => (1 - U * Uᴴ) * single y x (1 : ℂ)
  | _, _ => 0

theorem inclusionFrame_true (U : Matrix Y X ℂ) (a : X ⊕ (X × Y)) :
    inclusionFrame U true a = U ∨ inclusionFrame U true a = 0 := by
  cases a <;> simp [inclusionFrame]

theorem IsIsometry.conjTranspose_mul_inclusionFrame_false (hU : U.IsIsometry)
    (a : X ⊕ (X × Y)) : Uᴴ * inclusionFrame U false a = 0 := by
  cases a with
  | inl => simp [inclusionFrame]
  | inr p =>
    change Uᴴ * ((1 - U * Uᴴ) * single p.2 p.1 (1 : ℂ)) = 0
    rw [← Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,
      show Uᴴ * U = 1 from hU, Matrix.one_mul, sub_self, Matrix.zero_mul]

private theorem complement_idem (hU : U.IsIsometry) :
    (1 - U * Uᴴ) * (1 - U * Uᴴ) = 1 - U * Uᴴ := by
  rw [sub_mul, Matrix.one_mul, Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,
    show Uᴴ * U = 1 from hU, Matrix.one_mul, sub_self, Matrix.mul_zero, sub_zero]

omit [Fintype X] in
private theorem sum_units_right (R : Matrix Y Y ℂ) (x : X) :
    ∑ y : Y, (single x y (1 : ℂ) * R) * single y x (1 : ℂ) =
      R.trace • single x x (1 : ℂ) := by
  simp only [single_mul_mul_single, one_mul, mul_one, Matrix.trace, diag_apply, Finset.sum_smul]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  ext i j
  simp [single_apply, mul_ite]

/-- Sum of the initial Gram matrices. The two coefficients are the
dimensions of the original and complementary spaces. -/
theorem IsIsometry.sum_inclusionFrame_source (hU : U.IsIsometry) (b : Bool) :
    ∑ a, (inclusionFrame U b a)ᴴ * inclusionFrame U b a =
      ((if b then Fintype.card X else Fintype.card Y - Fintype.card X : ℕ) : ℂ) •
        (1 : Matrix X X ℂ) := by
  rw [Fintype.sum_sum_type]
  cases b with
  | true =>
    simp [inclusionFrame, show Uᴴ * U = 1 from hU, Nat.cast_smul_eq_nsmul]
  | false =>
    rw [Fintype.sum_prod_type]
    let R := 1 - U * Uᴴ
    have hr : R.trace = ((Fintype.card Y - Fintype.card X : ℕ) : ℂ) := by
      rw [show R = _ from rfl, trace_sub, trace_mul_comm, show Uᴴ * U = 1 from hU,
        trace_one, trace_one, Nat.cast_sub hU.card_le]
    have he (x : X) (y : Y) :
        (inclusionFrame U false (.inr (x, y)))ᴴ * inclusionFrame U false (.inr (x, y)) =
          single x y (1 : ℂ) * R * single y x (1 : ℂ) := by
      simp only [inclusionFrame, conjTranspose_mul, conjTranspose_single, star_one,
        conjTranspose_sub, conjTranspose_one, conjTranspose_conjTranspose]
      rw [← Matrix.mul_assoc, Matrix.mul_assoc (single x y _), complement_idem hU]
    simp only [he, sum_units_right, hr, ← Finset.smul_sum, sum_single_one]
    simp [inclusionFrame]

/-- On the target side, summing over both branches gives the identity
times the source dimension. -/
theorem IsIsometry.sum_inclusionFrame_target (hU : U.IsIsometry) :
    ∑ b, ∑ a, inclusionFrame U b a * (inclusionFrame U b a)ᴴ =
      (Fintype.card X : ℂ) • (1 : Matrix Y Y ℂ) := by
  let R := 1 - U * Uᴴ
  have he (x : X) (y : Y) :
      inclusionFrame U false (.inr (x, y)) * (inclusionFrame U false (.inr (x, y)))ᴴ =
        R * single y y (1 : ℂ) * R := by
    simp only [inclusionFrame, conjTranspose_mul, conjTranspose_single, star_one,
      conjTranspose_sub, conjTranspose_one, conjTranspose_conjTranspose]
    rw [← Matrix.mul_assoc, Matrix.mul_assoc _ (single y x _), single_mul_single_same, one_mul]
  rw [Fintype.sum_bool, Fintype.sum_sum_type, Fintype.sum_sum_type]
  have ht : ∑ a : X × Y, inclusionFrame U false (.inr a) *
      (inclusionFrame U false (.inr a))ᴴ = Fintype.card X • R := by
    rw [Fintype.sum_prod_type]
    simp only [he, ← Matrix.sum_mul, ← Matrix.mul_sum, sum_single_one, Matrix.mul_one]
    rw [sum_const, card_univ, Matrix.smul_mul]
    exact congrArg (Fintype.card X • ·) (complement_idem hU)
  rw [ht]
  simp [inclusionFrame, R, Nat.cast_smul_eq_nsmul, smul_sub]

end Matrix
