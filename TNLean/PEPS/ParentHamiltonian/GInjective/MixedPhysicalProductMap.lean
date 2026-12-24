/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Mixed products of physical maps

A finite family of boundary maps and a finite family of internal-bond maps act
on the two corresponding configuration spaces. Their product acts separately
on every factor of a coherent sum, even when the two families have different
input and output dimensions. Conjugate transpose takes the adjoint of each
individual factor.

Source: SCP10, arXiv:1001.3807, Section 7, lines 2977–3019.
-/

@[expose] public section

noncomputable section

open scoped BigOperators Matrix

namespace TNLean.PEPS

section

variable {B E X Y P Q : Type*} [Fintype B] [Fintype E]

/-- The product matrix of boundary maps and internal-bond maps.
Source: SCP10, Section 7, lines 2977–3019. -/
def mixedPhysicalProductMatrix (F : B → Matrix Y X ℂ) (K : E → Matrix Q P ℂ) :
    Matrix ((B → Y) × (E → Q)) ((B → X) × (E → P)) ℂ :=
  fun τ σ => (∏ b, F b (τ.1 b) (σ.1 b)) * ∏ e, K e (τ.2 e) (σ.2 e)

/-- Taking the adjoint takes the adjoint of every boundary and internal factor.
Source: SCP10, Section 7, lines 3008–3019. -/
theorem mixedPhysicalProductMatrix_conjTranspose
    (F : B → Matrix Y X ℂ) (K : E → Matrix Q P ℂ) :
    (mixedPhysicalProductMatrix F K).conjTranspose =
      mixedPhysicalProductMatrix (fun b => (F b).conjTranspose)
        (fun e => (K e).conjTranspose) := by
  ext σ τ
  simp only [mixedPhysicalProductMatrix, Matrix.conjTranspose_apply, star_mul,
    star_prod, mul_comm]

variable [DecidableEq B] [DecidableEq E] [Fintype X] [Fintype P]

/-- The physical linear map associated to the mixed product matrix.
Source: SCP10, Section 7, lines 2977–3019. -/
def mixedPhysicalProductMap (F : B → Matrix Y X ℂ) (K : E → Matrix Q P ℂ) :
    (((B → X) × (E → P)) → ℂ) →ₗ[ℂ] (((B → Y) × (E → Q)) → ℂ) :=
  Matrix.mulVecLin (mixedPhysicalProductMatrix F K)

/-- The coefficient of the mixed product map. -/
theorem mixedPhysicalProductMap_apply (F : B → Matrix Y X ℂ) (K : E → Matrix Q P ℂ)
    (ψ : ((B → X) × (E → P)) → ℂ) (τ : (B → Y) × (E → Q)) :
    mixedPhysicalProductMap F K ψ τ =
      ∑ σ : (B → X) × (E → P),
        ((∏ b, F b (τ.1 b) (σ.1 b)) * ∏ e, K e (τ.2 e) (σ.2 e)) * ψ σ := rfl

/-- A mixed product map acts separately on every factor of a coherent sum.
Source: SCP10, Section 7, lines 2977–3019. -/
theorem mixedPhysicalProductMap_sum_prod {A : Type*} [Fintype A]
    (F : B → Matrix Y X ℂ) (K : E → Matrix Q P ℂ) (w : A → ℂ)
    (x : B → A → X → ℂ) (y : E → A → P → ℂ) :
    mixedPhysicalProductMap F K
        (fun σ => ∑ a, w a * (∏ b, x b a (σ.1 b)) * ∏ e, y e a (σ.2 e)) =
      fun τ => ∑ a, w a * (∏ b, (F b *ᵥ x b a) (τ.1 b)) *
        ∏ e, (K e *ᵥ y e a) (τ.2 e) := by
  ext τ
  simp only [mixedPhysicalProductMap_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  calc
    _ = w a * ∑ σ : (B → X) × (E → P),
        (∏ b, F b (τ.1 b) (σ.1 b) * x b a (σ.1 b)) *
          ∏ e, K e (τ.2 e) (σ.2 e) * y e a (σ.2 e) := by
      simp only [Finset.mul_sum, Finset.prod_mul_distrib, mul_assoc, mul_left_comm,
        mul_comm]
    _ = w a * ((∏ b, ∑ i : X, F b (τ.1 b) i * x b a i) *
        ∏ e, ∑ j : P, K e (τ.2 e) j * y e a j) := by
      rw [Fintype.sum_prod_type]
      simp only [← Finset.mul_sum, ← Finset.sum_mul]
      rw [Fintype.prod_sum, Fintype.prod_sum]
    _ = _ := by rw [mul_assoc]; rfl

/-- After a mixed product map has expanded each boundary factor of a coherent sum as a
combination `∑ z, c b z * x b a z`, the coherent sum is the combination of the coherent
sums with fixed boundary labels, weighted by the product of the boundary coefficients.
Source: SCP10, Section 7, lines 2977–3019. -/
theorem sum_prod_sum_mul_eq_sum_prod_smul {A Z T : Type*} [Fintype A] [Fintype Z]
    (w : A → ℂ) (c : B → Z → ℂ) (x : B → A → Z → Y → ℂ) (y : A → (B → Y) × T → ℂ) :
    (fun τ : (B → Y) × T => ∑ a, w a * (∏ b, ∑ z, c b z * x b a z (τ.1 b)) * y a τ) =
      ∑ ζ : B → Z, (∏ b, c b (ζ b)) •
        fun τ : (B → Y) × T => ∑ a, w a * (∏ b, x b a (ζ b) (τ.1 b)) * y a τ := by
  funext τ
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.prod_sum]
  simp only [Finset.mul_sum, Finset.sum_mul, Finset.prod_mul_distrib]
  refine Finset.sum_congr rfl fun ζ _ => ?_
  ring

end

/-- Multiplication of mixed product matrices is componentwise. -/
theorem mixedPhysicalProductMatrix_mul {B E X Y Z P Q T : Type*}
    [Fintype B] [Fintype E] [DecidableEq B] [DecidableEq E] [Fintype Y] [Fintype Q]
    (F : B → Matrix Z Y ℂ) (K : E → Matrix T Q ℂ)
    (F' : B → Matrix Y X ℂ) (K' : E → Matrix Q P ℂ) :
    mixedPhysicalProductMatrix F K * mixedPhysicalProductMatrix F' K' =
      mixedPhysicalProductMatrix (fun b => F b * F' b) (fun e => K e * K' e) := by
  classical
  ext τ σ
  simp only [Matrix.mul_apply, mixedPhysicalProductMatrix]
  simp_rw [mul_mul_mul_comm, ← Finset.prod_mul_distrib]
  rw [Fintype.sum_prod_type]
  simp only [← Finset.mul_sum, ← Finset.sum_mul]
  rw [Fintype.prod_sum, Fintype.prod_sum]

/-- The mixed product of identity matrices is the identity. -/
theorem mixedPhysicalProductMatrix_one {B E X P : Type*}
    [Fintype B] [Fintype E] [DecidableEq X] [DecidableEq P] :
    mixedPhysicalProductMatrix (fun _ : B => (1 : Matrix X X ℂ))
      (fun _ : E => (1 : Matrix P P ℂ)) = 1 := by
  classical
  ext τ σ
  simp only [mixedPhysicalProductMatrix, Matrix.one_apply, Finset.prod_ite_zero]
  simp only [Finset.mem_univ, forall_true_left, funext_iff, Prod.ext_iff]
  split_ifs <;> simp_all

end TNLean.PEPS
