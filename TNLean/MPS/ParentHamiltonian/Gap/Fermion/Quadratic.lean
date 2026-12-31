/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Algebra.Kronecker.JordanWigner
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Number-preserving quadratic Hamiltonians

We use the Jordan--Wigner representation of the canonical anticommutation
relations to pass from a matrix `A` on one-particle amplitudes to the operator
`∑ i j, A i j • cᵢ† cⱼ` on all occupation configurations. A rectangular
factorization on the one-particle space becomes a sum over the intermediate
modes. In particular a Gram factorization becomes a sum of squares.

The creation and annihilation maps below are both linear, with the latter
taking the coefficients of a covector. This choice also permits nonunitary
changes of the one-particle basis.
-/

@[expose] public section

noncomputable section

open Matrix
open scoped BigOperators ComplexConjugate

namespace ManyBody.Fermion

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- Creation in the mode with column of amplitudes `v`. -/
def create (v : V → ℂ) : Matrix (V → Fin 2) (V → Fin 2) ℂ :=
  ∑ i, v i • (annihilation i)ᴴ

/-- Annihilation with the row of coefficients `w`. -/
def destroy (w : V → ℂ) : Matrix (V → Fin 2) (V → Fin 2) ℂ :=
  ∑ i, w i • annihilation i

/-- The number-preserving second quantization of a one-particle matrix. -/
def quadratic (A : Matrix V V ℂ) : Matrix (V → Fin 2) (V → Fin 2) ℂ :=
  ∑ i, ∑ j, A i j • ((annihilation i)ᴴ * annihilation j)

theorem create_smul (z : ℂ) (v : V → ℂ) : create (z • v) = z • create v := by
  simp only [create, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]

theorem conjTranspose_destroy (w : V → ℂ) : (destroy w)ᴴ = create (star w) := by
  simp [destroy, create, conjTranspose_sum]

/-- A bilinear version of the mixed canonical anticommutation relation. -/
theorem destroy_create_add (w v : V → ℂ) :
    destroy w * create v + create v * destroy w = (w ⬝ᵥ v) • (1 : Matrix (V → Fin 2) _ ℂ) := by
  unfold destroy
  rw [Matrix.sum_mul, Matrix.mul_sum, ← Finset.sum_add_distrib]
  simp only [dotProduct, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, ← smul_add, mul_smul]
  unfold create
  rw [Matrix.mul_sum, Matrix.sum_mul, ← Finset.sum_add_distrib]
  simp [← smul_add, annihilation_mul_creation_add,
    smul_ite]

/-- Two creation operators anticommute. -/
theorem create_create_add (v w : V → ℂ) : create v * create w + create w * create v = 0 := by
  have he (i j : V) :
      (annihilation i)ᴴ * (annihilation j)ᴴ + (annihilation j)ᴴ * (annihilation i)ᴴ = 0 := by
    simpa only [conjTranspose_add, conjTranspose_mul, conjTranspose_zero] using
      congrArg Matrix.conjTranspose (annihilation_mul_annihilation_add j i)
  conv_lhs =>
    lhs; lhs; unfold create
  conv_lhs =>
    rhs; rhs; unfold create
  rw [Matrix.sum_mul, Matrix.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, ← smul_add]
  unfold create
  rw [Matrix.mul_sum, Matrix.sum_mul, ← Finset.sum_add_distrib]
  simp [← smul_add, he]

/-- A mode can be filled only once. -/
theorem create_mul_self (v : V → ℂ) : create v * create v = 0 := by
  have h := create_create_add v v
  rw [← two_smul ℂ] at h
  exact (smul_eq_zero.mp h).resolve_left (by norm_num)

/-- Annihilation kills the configuration with no particles. -/
theorem destroy_vacuum (w : V → ℂ) :
    destroy w *ᵥ Pi.single (fun _ ↦ 0) 1 = 0 := by
  rw [destroy, sum_mulVec]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [smul_mulVec, mulVec_single_one]
  suffices (annihilation i).col (fun _ ↦ 0) = 0 by rw [this, smul_zero]
  funext σ
  rw [col_apply, annihilation, piKronecker_apply]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  simp only [jordanWignerFactor, lt_self_iff_false, ↓reduceIte]
  generalize σ i = b
  fin_cases b <;> simp [qubitLowering]

variable {W : Type*} [Fintype W]

/-- A rectangular factorization on one-particle amplitudes yields a sum
of products of creators and annihilators. -/
theorem quadratic_mul (U : Matrix V W ℂ) (B : Matrix W V ℂ) :
    quadratic (U * B) = ∑ k, create (U.col k) * destroy (B.row k) := by
  simp only [quadratic, Matrix.mul_apply, Finset.sum_smul]
  conv_lhs =>
    arg 2; ext i; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [create, Matrix.sum_mul]
  simp only [destroy, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul, col_apply,
    row_apply, mul_comm (U _ k) (B k _)]

/-- The lift of a positive Gram matrix is a sum of squares, one for each row. -/
theorem quadratic_gram (B : Matrix W V ℂ) :
    quadratic (Bᴴ * B) = ∑ k, (destroy (B.row k))ᴴ * destroy (B.row k) := by
  rw [quadratic_mul]
  simp only [conjTranspose_destroy]
  rfl

/-- A diagonal factor in a change of basis weights the mode occupations. -/
theorem quadratic_mul_diagonal_mul [DecidableEq W] (U : Matrix V W ℂ) (d : W → ℂ)
    (B : Matrix W V ℂ) :
    quadratic (U * diagonal d * B) =
      ∑ k, d k • (create (U.col k) * destroy (B.row k)) := by
  rw [quadratic_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h : (U * diagonal d).col i = d i • U.col i := by
    funext j
    simp [Matrix.mul_diagonal, mul_comm]
  rw [h, create_smul, Matrix.smul_mul]

end ManyBody.Fermion
