/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.CanonicalForm.Periodic.CyclicWordSpan

/-!
# Projections onto the cyclic matrix spaces

Only algebraic orthogonality and summation to the identity are required.
In the convention of arXiv:1708.00029, Lemma `bdcf`, a degree-`i` matrix
carries sector `u+i` to sector `u`. The projection keeps exactly those
rectangular blocks.

Project result.
-/

@[expose] public section

noncomputable section

open scoped Matrix BigOperators

namespace MPSTensor

variable {D m : ℕ} [NeZero m]
variable (Q : ZMod m → Matrix (Fin D) (Fin D) ℂ)

/-- Retain the blocks from sector `u+n` to sector `u`. -/
def cyclicProjection (n : ℕ) : Module.End ℂ (Matrix (Fin D) (Fin D) ℂ) where
  toFun X := ∑ u, Q u * X * Q (u + n)
  map_add' X Y := by simp only [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
  map_smul' a X := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply, Finset.smul_sum]

/-- Multiplying on the left by a degree-`i` matrix shifts the projection by `i`. -/
theorem cyclicProjection_mul {i : ℕ} {X : Matrix (Fin D) (Fin D) ℂ}
    (hx : X ∈ cyclicMatrixSubspace Q i) (j : ℕ) (Y : Matrix (Fin D) (Fin D) ℂ) :
    cyclicProjection Q (i + j) (X * Y) = X * cyclicProjection Q j Y := by
  change ∑ u, Q u * (X * Y) * Q (u + ↑(i + j)) = X * ∑ u, Q u * Y * Q (u + j)
  rw [Matrix.mul_sum]
  refine Fintype.sum_equiv (Equiv.addRight (i : ZMod m)) _ _ fun u ↦ ?_
  rw [← Matrix.mul_assoc, hx u]
  simp only [show (Equiv.addRight (i : ZMod m)) u = u + i from rfl,
    Nat.cast_add, add_assoc, Matrix.mul_assoc]

/-- The projection depends only on the degree modulo the period. -/
theorem cyclicProjection_periodic (n : ℕ) :
    cyclicProjection Q (n + m) = cyclicProjection Q n := by
  apply LinearMap.ext
  intro Y
  simp [cyclicProjection]

variable (ho : ∀ u v, Q u * Q v = if u = v then Q u else 0)
variable (he : ∑ u, Q u = 1)

include ho

/-- Orthogonality separates distinct degrees within one period. -/
theorem cyclicProjection_zero {i j : ℕ} (hij : i < j) (hj : j < i + m)
    {X : Matrix (Fin D) (Fin D) ℂ} (hx : X ∈ cyclicMatrixSubspace Q i) :
    cyclicProjection Q j X = 0 := by
  have hne : (i : ZMod m) ≠ j := by
    intro h
    have hz : ((j - i : ℕ) : ZMod m) = 0 := by rw [Nat.cast_sub hij.le, h, sub_self]
    have := Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff _ _).mp hz) (by omega)
    omega
  refine Finset.sum_eq_zero fun u _ ↦ ?_
  rw [hx u, Matrix.mul_assoc, ho, ite_eq_right (fun h ↦ hne (add_left_cancel h)), Matrix.mul_zero]

include he

/-- Every matrix of the given degree is fixed. -/
theorem cyclicProjection_fixed {n : ℕ} {X : Matrix (Fin D) (Fin D) ℂ}
    (hx : X ∈ cyclicMatrixSubspace Q n) :
    cyclicProjection Q n X = X := by
  calc
    _ = ∑ u, Q u * X := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [hx u, Matrix.mul_assoc, ho, ite_eq_left rfl]
    _ = X := by rw [← Matrix.sum_mul, he, Matrix.one_mul]

/-- Range of the block projection is exactly the cyclic matrix subspace. -/
theorem range_cyclicProjection (n : ℕ) :
    LinearMap.range (cyclicProjection Q n) = cyclicMatrixSubspace Q n := by
  refine le_antisymm ?_ (fun X hx ↦ ⟨X, cyclicProjection_fixed Q ho he hx⟩)
  rintro _ ⟨Y, rfl⟩ v
  change Q v * (∑ u, Q u * Y * Q (u + n)) = (∑ u, Q u * Y * Q (u + n)) * Q (v + n)
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ho, Matrix.mul_assoc (Q u * Y), ho]
  by_cases h : v = u
  · simp [h]
  · rw [ite_eq_right h, ite_eq_right (fun heq ↦ h (add_right_cancel heq).symm)]
    simp

end MPSTensor
