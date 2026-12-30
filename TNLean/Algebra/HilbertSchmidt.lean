/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Analysis.Norm.FrobeniusHilbert

/-!
# The Hilbert–Schmidt norm alongside the matrix operator norm

A separate function avoids switching global norm instances when
estimating products. In particular, the ideal inequalities below have
constant one in every dimension.
-/

@[expose] public section

noncomputable section

open Finset
open scoped Matrix

namespace Matrix

variable {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]

section Frobenius

open scoped Matrix.Norms.Frobenius

/-- The unnormalized Hilbert–Schmidt norm, with its own notation-free
name for use in operator norm estimates. -/
def hsNorm (A : Matrix m n ℂ) : ℝ := ‖A‖

theorem hsNorm_nonneg (A : Matrix m n ℂ) : 0 ≤ hsNorm A := norm_nonneg A

@[simp] theorem hsNorm_zero : hsNorm (0 : Matrix m n ℂ) = 0 := norm_zero

theorem hsNorm_eq_zero_iff {A : Matrix m n ℂ} : hsNorm A = 0 ↔ A = 0 := norm_eq_zero

theorem hsNorm_sub_le (A B : Matrix m n ℂ) : hsNorm (A - B) ≤ hsNorm A + hsNorm B :=
  norm_sub_le A B

theorem hsNorm_sum_le {ι : Type*} (s : Finset ι) (A : ι → Matrix m n ℂ) :
    hsNorm (∑ i ∈ s, A i) ≤ ∑ i ∈ s, hsNorm (A i) :=
  norm_sum_le _ _

theorem hsNorm_real_smul (r : ℝ) (A : Matrix m n ℂ) : hsNorm (r • A) = |r| * hsNorm A :=
  (norm_smul r A).trans (by rw [Real.norm_eq_abs]; rfl)

theorem hsNorm_sq (A : Matrix m n ℂ) : hsNorm A ^ 2 = frobeniusNormSq A := rfl

theorem hsNorm_conjTranspose (A : Matrix m n ℂ) : Aᴴ.hsNorm = A.hsNorm :=
  frobenius_norm_conjTranspose A

end Frobenius

open scoped Matrix.Norms.L2Operator

theorem hsNorm_sq_eq_trace (A : Matrix m n ℂ) :
    hsNorm A ^ 2 = (Aᴴ * A).trace.re := by
  rw [hsNorm_sq, frobeniusNormSq_eq_re_trace_mul_conjTranspose, trace_mul_comm]

theorem hsNorm_sq_eq_sum (A : Matrix m n ℂ) :
    hsNorm A ^ 2 = ∑ i, ∑ j, ‖A i j‖ ^ 2 :=
  frobeniusNormSq_eq_sum_norm_sq A

theorem hsNorm_sq_sub (A B : Matrix m n ℂ) :
    hsNorm (A - B) ^ 2 = hsNorm A ^ 2 + hsNorm B ^ 2 - 2 * (Aᴴ * B).trace.re := by
  have he : (Bᴴ * A).trace.re = (Aᴴ * B).trace.re := by
    simpa using congrArg Complex.re (trace_conjTranspose (Aᴴ * B))
  simp only [hsNorm_sq_eq_trace, conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, trace_sub,
    Complex.sub_re, he]
  ring

theorem hsNorm_parallelogram (A B : Matrix m n ℂ) :
    hsNorm (A + B) ^ 2 + hsNorm (A - B) ^ 2 = 2 * (hsNorm A ^ 2 + hsNorm B ^ 2) := by
  simp only [hsNorm_sq_eq_trace, conjTranspose_sub, conjTranspose_add, Matrix.sub_mul,
    Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add, trace_sub, trace_add,
    Complex.sub_re, Complex.add_re]
  ring

theorem hsNorm_unitary_mul [DecidableEq m] {U : Matrix m m ℂ} (hU : U ∈ unitaryGroup m ℂ)
    (A : Matrix m n ℂ) : hsNorm (U * A) = hsNorm A :=
  (sq_eq_sq₀ (hsNorm_nonneg _) (hsNorm_nonneg _)).mp (frobeniusNormSq_unitary_mul _ _ hU)

theorem hsNorm_mul_unitary [DecidableEq n] {U : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ)
    (A : Matrix m n ℂ) : hsNorm (A * U) = hsNorm A :=
  (sq_eq_sq₀ (hsNorm_nonneg _) (hsNorm_nonneg _)).mp (frobeniusNormSq_mul_unitary _ _ hU)

theorem hsNorm_mul_le [DecidableEq n] (A : Matrix m n ℂ) (B : Matrix n p ℂ) :
    hsNorm (A * B) ≤ ‖A‖ * hsNorm B := by
  apply (sq_le_sq₀ (hsNorm_nonneg _) (mul_nonneg (norm_nonneg _) (hsNorm_nonneg _))).mp
  rw [mul_pow, hsNorm_sq_eq_sum, hsNorm_sq_eq_sum, sum_comm, sum_comm (s := univ (α := n)),
    Finset.mul_sum]
  apply sum_le_sum
  intro j _
  have h := pow_le_pow_left₀ (norm_nonneg _) (l2_opNorm_mulVec A (fun i ↦ B i j)) 2
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at h
  exact h

theorem hsNorm_mul_le' [DecidableEq p] (A : Matrix m n ℂ) (B : Matrix n p ℂ) :
    hsNorm (A * B) ≤ ‖B‖ * hsNorm A := by
  classical
  rw [← hsNorm_conjTranspose, conjTranspose_mul]
  simpa only [hsNorm_conjTranspose, l2_opNorm_conjTranspose] using hsNorm_mul_le Bᴴ Aᴴ

/-- Commuting a bounded operator past a Hilbert–Schmidt operator. -/
theorem hsNorm_commutator_le [DecidableEq m] (A B : Matrix m m ℂ) :
    hsNorm (A * B - B * A) ≤ 2 * ‖B‖ * hsNorm A := by
  rw [mul_assoc, two_mul]
  exact (hsNorm_sub_le _ _).trans (add_le_add (hsNorm_mul_le' _ _) (hsNorm_mul_le _ _))

theorem continuous_hsNorm_sq :
    Continuous (fun A : Matrix m n ℂ ↦ hsNorm A ^ 2) := by
  simp only [hsNorm_sq_eq_sum]
  fun_prop

end Matrix
