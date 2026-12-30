/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.Wielandt.CyclicMatrix

/-!
# A companion matrix and a rank-one letter

Put `B = S + |1⟩⟨D-1|` where `S` is the cyclic shift, and
`A = |0⟩⟨D-1| B^D`. Both use zero-based coordinates. The identity
`B^D = 1 + B` makes `A` return at lengths `D-1` and `D`. The factor `B^D`
also gives an input vector that obstructs spreading at length `D(D-1)`.

Project construction for the index question of quant-ph/0608197,
`MPSarchive.tex`, lines 2094–2111. The cyclic example of arXiv:0909.5347,
`main.tex`, lines 691–700, uses the two summands of `B` as separate letters.
-/

@[expose] public section

noncomputable section

open scoped Matrix BigOperators Fin.NatCast
open Matrix

namespace MPSTensor.CompanionWielandt

variable {D : ℕ} [NeZero D]

open CyclicWielandt (shift jump shift_pow_mul_single single_mul_shift_pow one_add_last)

/-- The companion matrix of `x^D - x - 1` in the monomial basis. -/
def companion (D : ℕ) [NeZero D] : Matrix (Fin D) (Fin D) ℂ := shift D + jump D

/-- The rank-one return letter. -/
def reset (D : ℕ) [NeZero D] : Matrix (Fin D) (Fin D) ℂ :=
  single 0 ((D - 1 : ℕ) : Fin D) 1 * companion D ^ D

/-- A binary tensor with simultaneous slow matrix and vector spreading. -/
def tensor (D : ℕ) [NeZero D] : MPSTensor 2 D := ![companion D, reset D]

@[simp] theorem tensor_zero : tensor D 0 = companion D := by simp [tensor]

@[simp] theorem tensor_one : tensor D 1 = reset D := by simp [tensor]

private theorem shift_single (i j : Fin D) :
    shift D * single i j (1 : ℂ) = single (i + 1) j 1 := by
  simpa using shift_pow_mul_single 1 i j 1

/-- Before wrapping, the companion acts by a pure shift on the first column. -/
theorem pow_mul_single (k : ℕ) (hk : k < D) (j : Fin D) :
    companion D ^ k * single 0 j 1 = single (k : Fin D) j 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hn : ((D - 1 : ℕ) : Fin D) ≠ (k : Fin D) := by
      rw [Fin.natCast_eq_mk (by omega : D - 1 < D), Fin.natCast_eq_mk (by omega : k < D)]
      exact fun he ↦ by have := congrArg Fin.val he; simp at this; omega
    rw [pow_succ', Matrix.mul_assoc, ih (by omega), companion, Matrix.add_mul, shift_single,
      jump, single_mul_single_of_ne _ _ _ _ hn, add_zero, Nat.cast_succ]

private theorem pow_dim_mul_single_zero (hD : 2 ≤ D) (j : Fin D) :
    companion D ^ D * single 0 j 1 = (1 + companion D) * single 0 j 1 := by
  have hin : ((D - 1 : ℕ) : Fin D) ≠ 0 := by
    rw [Fin.natCast_eq_mk (by omega : D - 1 < D)]
    exact fun he ↦ by have := congrArg Fin.val he; simp at this; omega
  rw [show companion D ^ D = companion D * companion D ^ (D - 1) by
        rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ D)],
    Matrix.mul_assoc, pow_mul_single _ (by omega), companion, Matrix.add_mul,
    Matrix.add_mul, Matrix.one_mul, Matrix.add_mul, shift_single, shift_single,
    add_comm ((D - 1 : ℕ) : Fin D) 1, one_add_last hD, jump,
    single_mul_single_same, single_mul_single_of_ne _ _ _ _ hin, one_mul, zero_add, add_zero]

/-- The defining recurrence holds as a matrix identity. -/
theorem pow_dim (hD : 2 ≤ D) : companion D ^ D = 1 + companion D := by
  have h (i : Fin D) : companion D ^ D * single i i 1 =
      (1 + companion D) * single i i 1 := by
    have hi := pow_mul_single i.val i.isLt i
    rw [Fin.cast_val_eq_self] at hi
    rw [← hi, ← Matrix.mul_assoc, ← pow_add, Nat.add_comm D, pow_add, Matrix.mul_assoc,
      pow_dim_mul_single_zero hD, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.mul_add, Matrix.add_mul 1 (companion D) (companion D ^ i.val),
      Matrix.mul_one, Matrix.one_mul, ← pow_succ, ← pow_succ']
  calc
    _ = companion D ^ D * ∑ i : Fin D, single i i 1 := by rw [sum_single_one, Matrix.mul_one]
    _ = (1 + companion D) * ∑ i : Fin D, single i i 1 := by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ h i
    _ = _ := by rw [sum_single_one, Matrix.mul_one]

/-- The inverse of the companion is `B^(D-1) - 1`. -/
theorem companion_isUnit (hD : 2 ≤ D) : IsUnit (companion D) := by
  refine ⟨⟨companion D, companion D ^ (D - 1) - 1, ?_, ?_⟩, rfl⟩
  · rw [Matrix.mul_sub, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ D),
      pow_dim hD, Matrix.mul_one, add_sub_cancel_right]
  · rw [Matrix.sub_mul, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ D),
      pow_dim hD, Matrix.one_mul, add_sub_cancel_right]

/-- In the first turn the last coordinate is reached only at step `D-1`. -/
theorem pow_last_zero (k : ℕ) (hk : k < D) :
    (companion D ^ k) ((D - 1 : ℕ) : Fin D) 0 = if k = D - 1 then 1 else 0 := by
  have h := congrArg (fun X : Matrix (Fin D) (Fin D) ℂ ↦ X ((D - 1 : ℕ) : Fin D) 0)
    (pow_mul_single k hk 0)
  simpa [Matrix.single_apply, Fin.natCast_eq_mk (by omega : D - 1 < D),
    Fin.natCast_eq_mk hk] using h

/-- Multiplying between two resets reads off one entry of a matrix power. -/
theorem reset_pow_reset (k : ℕ) :
    reset D * companion D ^ k * reset D =
      (companion D ^ (D + k)) ((D - 1 : ℕ) : Fin D) 0 • reset D := by
  rw [reset, Matrix.mul_assoc _ (companion D ^ D) _, ← pow_add, ← Matrix.mul_assoc,
    single_mul_mul_single, ← Matrix.smul_mul, Matrix.smul_single, smul_eq_mul, one_mul, mul_one]

end MPSTensor.CompanionWielandt
