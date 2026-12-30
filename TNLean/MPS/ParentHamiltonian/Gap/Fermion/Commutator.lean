/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.ParentHamiltonian.Gap.Fermion.Parity

/-!
# Commutators and particle-number conservation

The quadratic lift intertwines the one-particle Lie bracket with the
operator commutator. In particular every such lift commutes with the
number operator, even for non-Hermitian one-particle matrices. The same
conservation law holds if the quadratic expression depends on parity.
-/

@[expose] public section

noncomputable section

open Matrix

namespace ManyBody.Fermion

variable {V : Type*} [Fintype V] [LinearOrder V]

theorem destroy_destroy_add (v w : V → ℂ) :
    destroy v * destroy w + destroy w * destroy v = 0 := by
  have h := congrArg Matrix.conjTranspose (create_create_add (star w) (star v))
  simpa only [← conjTranspose_destroy, conjTranspose_add, conjTranspose_mul,
    conjTranspose_conjTranspose, conjTranspose_zero] using h

private theorem create_destroy_comm_create (u v w : V → ℂ) :
    create u * destroy w * create v - create v * (create u * destroy w) =
      (w ⬝ᵥ v) • create u := by
  rw [Matrix.mul_assoc, eq_sub_of_add_eq (destroy_create_add w v), Matrix.mul_sub,
    Matrix.mul_smul, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    eq_neg_of_add_eq_zero_left (create_create_add v u), Matrix.neg_mul, sub_neg_eq_add,
    sub_add_cancel]

private theorem create_destroy_comm_destroy (u v w : V → ℂ) :
    create u * destroy w * destroy v - destroy v * (create u * destroy w) =
      -((v ⬝ᵥ u) • destroy w) := by
  rw [Matrix.mul_assoc, eq_neg_of_add_eq_zero_left (destroy_destroy_add w v), Matrix.mul_neg,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, eq_sub_of_add_eq (destroy_create_add v u),
    Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul]
  abel

/-- A creation operator transforms by the one-particle action. -/
theorem quadratic_comm_create (A : Matrix V V ℂ) (v : V → ℂ) :
    quadratic A * create v - create v * quadratic A = create (A *ᵥ v) := by
  have h : quadratic A = ∑ i, create (A.col i) * destroy ((1 : Matrix V V ℂ).row i) := by
    rw [← quadratic_mul, Matrix.mul_one]
  rw [h, Matrix.sum_mul, Matrix.mul_sum, ← Finset.sum_sub_distrib]
  simp only [create_destroy_comm_create, show ∀ i, (1 : Matrix V V ℂ).row i ⬝ᵥ v = v i from
    fun i ↦ congrFun (one_mulVec v) i]
  simp only [create, Finset.smul_sum, mulVec, dotProduct, Finset.sum_smul, smul_smul, col_apply]
  rw [Finset.sum_comm]
  simp only [mul_comm (v _)]

/-- An annihilator transforms by the contragredient action. -/
theorem quadratic_comm_destroy (A : Matrix V V ℂ) (v : V → ℂ) :
    quadratic A * destroy v - destroy v * quadratic A = -destroy (v ᵥ* A) := by
  have h : quadratic A = ∑ i, create ((1 : Matrix V V ℂ).col i) * destroy (A.row i) := by
    rw [← quadratic_mul, Matrix.one_mul]
  rw [h, Matrix.sum_mul, Matrix.mul_sum, ← Finset.sum_sub_distrib]
  simp only [create_destroy_comm_destroy, show ∀ i, v ⬝ᵥ (1 : Matrix V V ℂ).col i = v i from
    fun i ↦ congrFun (vecMul_one v) i, Finset.sum_neg_distrib]
  simp only [destroy, Finset.smul_sum, vecMul, dotProduct, Finset.sum_smul, smul_smul, row_apply]
  rw [Finset.sum_comm]

/-- **Second quantization preserves commutators.** -/
theorem quadratic_comm (A B : Matrix V V ℂ) :
    quadratic A * quadratic B - quadratic B * quadratic A =
      quadratic (A * B) - quadratic (B * A) := by
  have h : quadratic B = ∑ i, create (B.col i) * destroy ((1 : Matrix V V ℂ).row i) := by
    rw [← quadratic_mul, Matrix.mul_one]
  have hu := quadratic_mul (A * B) (1 : Matrix V V ℂ)
  rw [Matrix.mul_one] at hu
  rw [h, hu, quadratic_mul B A, Matrix.sum_mul, Matrix.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have he : (A * B).col i = A *ᵥ B.col i := rfl
  have hw : (1 : Matrix V V ℂ).row i ᵥ* A = A.row i :=
    congrArg (fun M ↦ M.row i) (Matrix.one_mul A)
  rw [he, ← hw, ← quadratic_comm_create, ← neg_neg (destroy (_ ᵥ* A)),
    ← quadratic_comm_destroy,
    Matrix.sub_mul, Matrix.mul_neg, Matrix.mul_sub, sub_neg_eq_add]
  simp only [Matrix.mul_assoc]
  abel

/-- Different particle counts cannot be connected by a quadratic lift. -/
theorem quadratic_eq_zero_of_card_ne (A : Matrix V V ℂ) {σ τ : V → Fin 2}
    (h : (occupied σ).card ≠ (occupied τ).card) : quadratic A σ τ = 0 := by
  have hc := quadratic_comm 1 A
  rw [Matrix.mul_one, Matrix.one_mul, sub_self, sub_eq_zero, quadratic_one] at hc
  have he := congrArg (fun M : Matrix (V → Fin 2) (V → Fin 2) ℂ ↦ M σ τ) hc
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal, energy_one, energy_one,
    mul_comm _ (quadratic A σ τ)]
    at he
  by_contra hne
  exact h (Nat.cast_injective (R := ℂ) (mul_left_cancel₀ hne he))

/-- A parity-dependent quadratic Hamiltonian still preserves each
individual particle number. -/
theorem eq_zero_of_parity_quadratic {H : Matrix (V → Fin 2) (V → Fin 2) ℂ}
    (h : ∀ p : ℂ, p = 1 ∨ p = -1 → ∃ A : Matrix V V ℂ,
      ∀ x, fermionParity *ᵥ x = p • x → H *ᵥ x = quadratic A *ᵥ x)
    {σ τ : V → Fin 2} (hne : (occupied σ).card ≠ (occupied τ).card) : H σ τ = 0 := by
  obtain ⟨A, hA⟩ := h _ (parity_eq_or τ)
  have ht := hA (Pi.single τ 1) (by
    rw [fermionParity_eq_diagonal, diagonal_mulVec_single]
    funext u
    by_cases hu : u = τ <;> simp [hu])
  rw [mulVec_single_one, mulVec_single_one] at ht
  exact (congrFun ht σ).trans (quadratic_eq_zero_of_card_ne A hne)

end ManyBody.Fermion
