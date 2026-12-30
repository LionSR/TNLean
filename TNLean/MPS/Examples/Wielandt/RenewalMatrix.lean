/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Tensor
public import QICLean.Kraus.Word
public import Mathlib.NumberTheory.FrobeniusNumber
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Binary tensors with prescribed return times

Take a nilpotent shift `J` and the letter `P = u e_{D-1}ᵀ`.
The nonzero coefficients of `u` determine all possible return lengths
between two occurrences of `P`. If `u 0 ≠ 0`, the left factors `J^i u`
form a triangular basis and `J^i P J^j` give matrix units in two bases.

Project examples for arXiv:1903.09439, `FinalversionOP.tex`,
lines 925–929 and 944–948, extending the two-delay construction.
-/

@[expose] public section

noncomputable section

open scoped Matrix BigOperators Fin.NatCast
open Matrix

namespace MPSTensor.Renewal

variable {D : ℕ} [NeZero D] {u : Fin D → ℂ}

/-- The final coordinate in zero-based indexing. -/
def last (D : ℕ) [NeZero D] : Fin D := ⟨D - 1, by have := NeZero.pos D; omega⟩

@[simp] theorem last_val : (last D).val = D - 1 := rfl

/-- The nilpotent shift from site `j` to site `j+1`, without wraparound. -/
def step (D : ℕ) : Matrix (Fin D) (Fin D) ℂ :=
  Matrix.of fun i j ↦ if i.val = j.val + 1 then 1 else 0

/-- The last coordinate is sent to `u`, all earlier ones to zero. -/
def reset (u : Fin D → ℂ) : Matrix (Fin D) (Fin D) ℂ :=
  vecMulVec u (Pi.single (last D) 1)

/-- The two letters with reset profile `u`. -/
def tensor (u : Fin D → ℂ) : MPSTensor 2 D := ![step D, reset u]

@[simp] theorem tensor_zero : tensor u 0 = step D := by simp [tensor]

@[simp] theorem tensor_one : tensor u 1 = reset u := by simp [tensor]

omit [NeZero D] in
/-- An entry at coordinate `j` permits a return of length `D-j`. -/
def returns (u : Fin D → ℂ) : Set ℕ :=
  {r | ∃ i : Fin D, u i ≠ 0 ∧ D - i.val = r}

omit [NeZero D] in
/-- All return times are positive and at most the dimension. -/
theorem return_bounds {r : ℕ} (hr : r ∈ returns u) : 0 < r ∧ r ≤ D := by
  obtain ⟨i, -, rfl⟩ := hr
  omega

omit [NeZero D] in
/-- Powers of the nilpotent shift. -/
theorem step_pow (k : ℕ) (i j : Fin D) :
    (step D ^ k) i j = if i.val = j.val + k then 1 else 0 := by
  induction k generalizing j with
  | zero => simp [Matrix.one_apply, Fin.ext_iff]
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    by_cases hj : j.val + 1 < D
    · let a : Fin D := ⟨j.val + 1, hj⟩
      rw [Finset.sum_eq_single a]
      · rw [ih]
        simp [step, a, show j.val + 1 + k = j.val + (k + 1) by omega]
      · intro b _ hb
        simp [step, show b.val ≠ j.val + 1 from fun he ↦ hb (Fin.ext he)]
      · simp
    · rw [Finset.sum_eq_zero (fun b _ ↦ by simp [step, show b.val ≠ j.val + 1 by omega])]
      simp [show i.val ≠ j.val + (k + 1) by omega]

omit [NeZero D] in
/-- Products with at least `D` consecutive shift letters vanish. -/
theorem step_pow_eq_zero {k : ℕ} (hk : D ≤ k) : step D ^ k = 0 := by
  ext i j
  rw [step_pow, ite_eq_right (by omega)]
  rfl

omit [NeZero D] in
theorem step_pow_mulVec (k : ℕ) (i : Fin D) :
    (step D ^ k *ᵥ u) i = if h : k ≤ i.val then u ⟨i.val - k, by omega⟩ else 0 := by
  rw [Matrix.mulVec_apply, dotProduct]
  simp only [Matrix.row_apply, step_pow]
  split
  · rename_i h
    rw [Finset.sum_eq_single (⟨i.val - k, by omega⟩ : Fin D)]
    · simp [Nat.sub_add_cancel h]
    · intro b _ hb
      simp [show i.val ≠ b.val + k from fun he ↦ hb (Fin.ext (by dsimp; omega))]
    · simp
  · exact Finset.sum_eq_zero (fun b _ ↦ by simp [show i.val ≠ b.val + k by omega])

/-- The nonzero return times are exactly the nonzero reset coefficients. -/
theorem return_iff (k : ℕ) :
    k + 1 ∈ returns u ↔ (step D ^ k *ᵥ u) (last D) ≠ 0 := by
  rw [step_pow_mulVec]
  have hl := last_val (D := D)
  constructor
  · rintro ⟨i, hi, he⟩
    have hk : k ≤ (last D).val := by omega
    have h : (⟨(last D).val - k, by omega⟩ : Fin D) = i := Fin.ext (by dsimp; omega)
    rw [dite_eq_left hk, h]
    exact hi
  · by_cases hk : k ≤ (last D).val
    · rw [dite_eq_left hk]
      intro h
      exact ⟨_, h, by dsimp; omega⟩
    · simp only [dite_eq_right hk, ne_eq, not_true_eq_false, false_implies]

/-- Composing two reset letters separated by shifts. -/
theorem reset_step_reset (k : ℕ) :
    reset u * step D ^ k * reset u = (step D ^ k *ᵥ u) (last D) • reset u := by
  rw [Matrix.mul_assoc, reset, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul_vecMulVec]
  ext i j
  simp [Matrix.vecMulVec_apply, mul_left_comm]

omit [NeZero D] in
/-- The Krylov matrix with columns `u, Ju, …, J^(D-1)u`. -/
def frame (u : Fin D → ℂ) : Matrix (Fin D) (Fin D) ℂ :=
  Matrix.of fun i j ↦ (step D ^ j.val *ᵥ u) i

/-- The frame is lower triangular with constant diagonal `u 0`. -/
theorem frame_isUnit (hu : u 0 ≠ 0) : IsUnit (frame u) := by
  have h : (frame u).IsLowerTriangular := by
    intro i j hij
    have ht : i < j := hij
    simp [frame, step_pow_mulVec, ht.not_ge]
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_of_isLowerTriangular _ h]
  apply isUnit_iff_ne_zero.mpr
  refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_
  simpa [frame, step_pow_mulVec] using hu

/-- The shifted resets are all matrix units after one change of basis
in the output. -/
theorem sandwich (i j : Fin D) :
    step D ^ i.val * reset u * step D ^ (D - 1 - j.val) =
      frame u * single i j 1 := by
  have hr : Pi.single (last D) 1 ᵥ* step D ^ (D - 1 - j.val) = Pi.single j 1 := by
    ext x
    simp [step_pow, Pi.single_apply, Fin.ext_iff,
      show D - 1 = x.val + (D - 1 - j.val) ↔ x.val = j.val by omega]
  rw [reset, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, hr,
    Matrix.single_eq_single_vecMulVec_single, Matrix.mul_vecMulVec, Matrix.mulVec_single_one]
  rfl

end MPSTensor.Renewal
