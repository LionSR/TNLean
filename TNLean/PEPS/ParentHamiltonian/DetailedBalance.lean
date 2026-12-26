/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# The parent Hamiltonian of a reversible Markov generator

Ge, Molnár and Cirac, [arXiv:1508.00570v2](https://arxiv.org/pdf/1508.00570), main text: if the
generator `S` of a continuous-time Markov chain satisfies detailed balance for the Gibbs
distribution `e^{-β H}` of a classical Hamiltonian, then `G = -e^{β H/2} S e^{-β H/2}` is Hermitian,
has the spectrum of `-S` and annihilates `e^{-β H/2} |+⟩^{⊗N}`.

The convention is that `S i j` is the rate from `j` to `i`, so the columns of `S` add up to zero.
Detailed balance reads `S i j e^{-β H(j)} = S j i e^{-β H(i)}`.
For such a generator with nonnegative rates `G` is positive semidefinite, so the vector
`∑ e^{-β H(i)/2} |i⟩` is a ground state.

## Main results

* `MarkovGenerator.hamiltonian_isHermitian`, `MarkovGenerator.hamiltonian_charpoly`
* `MarkovGenerator.hamiltonian_mulVec_groundVector`, `MarkovGenerator.hamiltonian_posSemidef`
-/

@[expose] public section

open Matrix
open scoped ComplexOrder

noncomputable section

namespace TNLean.PEPS.MarkovGenerator

variable {n : Type*} [Fintype n] [DecidableEq n] (β : ℝ) (H : n → ℝ) (S : Matrix n n ℝ)

/-- Detailed balance for the Gibbs distribution `e^{-β H}`. -/
def DetailedBalance : Prop :=
  ∀ i j, S i j * Real.exp (-β * H j) = S j i * Real.exp (-β * H i)

/-- The matrix `G = -e^{β H/2} S e^{-β H/2}`. -/
def hamiltonian : Matrix n n ℝ :=
  -(diagonal (fun i ↦ Real.exp (β / 2 * H i)) * S * diagonal fun i ↦ Real.exp (-(β / 2 * H i)))

/-- The vector `e^{-β H/2} |+⟩^{⊗N}` up to normalization. -/
def groundVector : n → ℝ := fun i ↦ Real.exp (-(β / 2 * H i))

variable {β H S}

theorem hamiltonian_apply (i j : n) : hamiltonian β H S i j =
    -(Real.exp (β / 2 * H i) * S i j * Real.exp (-(β / 2 * H j))) := by
  rw [hamiltonian, Matrix.neg_apply, mul_diagonal, diagonal_mul]

/-- Detailed balance makes `G` Hermitian. -/
theorem hamiltonian_isHermitian (h : DetailedBalance β H S) :
    (hamiltonian β H S).IsHermitian := by
  ext i j
  rw [conjTranspose_apply, star_trivial, hamiltonian_apply, hamiltonian_apply, neg_inj]
  have h1 : ∀ i j, Real.exp (β / 2 * H i) * S i j * Real.exp (-(β / 2 * H j)) =
      S i j * Real.exp (-β * H j) * Real.exp (β / 2 * H i + β / 2 * H j) := fun i j ↦ by
    rw [mul_comm (Real.exp _) (S i j), mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
    congr 2; ring
  rw [h1, h1, h j i, add_comm (β / 2 * H j)]

omit [Fintype n] [DecidableEq n] in
private theorem exp_mul_exp_neg (i : n) :
    Real.exp (β / 2 * H i) * Real.exp (-(β / 2 * H i)) = 1 := by
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

/-- `G` has the characteristic polynomial, hence the eigenvalues with multiplicities, of `-S`. -/
theorem hamiltonian_charpoly : (hamiltonian β H S).charpoly = (-S).charpoly := by
  have h1 : hamiltonian β H S = diagonal (fun i ↦ Real.exp (β / 2 * H i)) *
      (-S * diagonal fun i ↦ Real.exp (-(β / 2 * H i))) := by
    rw [hamiltonian, neg_mul, mul_neg, Matrix.mul_assoc]
  rw [h1, charpoly_mul_comm, Matrix.mul_assoc, diagonal_mul_diagonal]
  simp only [mul_comm (Real.exp (-(β / 2 * H _))), exp_mul_exp_neg, diagonal_one, Matrix.mul_one]

/-- `G` annihilates `e^{-β H/2} |+⟩^{⊗N}` if the Gibbs distribution is stationary, which follows
from detailed balance and conservation of probability. -/
theorem hamiltonian_mulVec_groundVector (h : DetailedBalance β H S) (h0 : ∀ j, ∑ i, S i j = 0) :
    hamiltonian β H S *ᵥ groundVector β H = 0 := by
  funext i
  change ∑ j, hamiltonian β H S i j * Real.exp (-(β / 2 * H j)) = 0
  have h1 : ∀ j, hamiltonian β H S i j * Real.exp (-(β / 2 * H j)) =
      -(Real.exp (β / 2 * H i) * Real.exp (-β * H i)) * S j i := fun j ↦ by
    have h2 : Real.exp (-(β / 2 * H j)) * Real.exp (-(β / 2 * H j)) = Real.exp (-β * H j) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hamiltonian_apply, neg_mul, neg_mul, neg_inj, mul_assoc, h2, mul_assoc, h i j]
    ring
  simp only [h1]
  rw [← Finset.mul_sum, h0, mul_zero]

/-- For nonnegative rates `G` is positive semidefinite:
`⟨x, G x⟩ = ½ ∑ S i j e^{-β H(j)} (x_i e^{β H(i)/2} - x_j e^{β H(j)/2})²`. -/
theorem hamiltonian_posSemidef (h : DetailedBalance β H S) (h0 : ∀ j, ∑ i, S i j = 0)
    (hS : ∀ i j, i ≠ j → 0 ≤ S i j) : (hamiltonian β H S).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg (hamiltonian_isHermitian h) fun x ↦ ?_
  let y : n → ℝ := fun i ↦ x i * Real.exp (β / 2 * H i)
  let w : n → n → ℝ := fun i j ↦ S i j * Real.exp (-β * H j)
  have hw : ∀ i j, w i j = w j i := h
  have h1 : ∀ i j, x i * (hamiltonian β H S i j * x j) = -(w i j * (y i * y j)) := fun i j ↦ by
    have h2 : Real.exp (-(β / 2 * H j)) =
        Real.exp (-β * H j) * Real.exp (β / 2 * H j) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hamiltonian_apply, h2]
    simp only [w, y]; ring
  have hcol : ∀ j, ∑ i, w i j * y j ^ 2 = 0 := fun j ↦ by
    simp only [w]
    rw [← Finset.sum_mul, ← Finset.sum_mul, h0, zero_mul, zero_mul]
  have h3 : ∑ i, ∑ j, w i j * (y i - y j) ^ 2 =
      2 * (star x ⬝ᵥ (hamiltonian β H S *ᵥ x)) := by
    have h4 : star x ⬝ᵥ (hamiltonian β H S *ᵥ x) = ∑ i, ∑ j, -(w i j * (y i * y j)) := by
      simp only [dotProduct, mulVec, Pi.star_apply, star_trivial, Finset.mul_sum, h1]
    have h5 : ∑ i, ∑ j, w i j * y j ^ 2 = 0 := by
      rw [Finset.sum_comm]; exact Finset.sum_eq_zero fun j _ ↦ hcol j
    have h6 : ∑ i, ∑ j, w i j * y i ^ 2 = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by simp only [hw i]; exact hcol i
    calc _ = ∑ i, ∑ j, (w i j * y i ^ 2 + w i j * y j ^ 2 + 2 * -(w i j * (y i * y j))) :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      _ = _ := by
          simp only [Finset.sum_add_distrib, h5, h6, ← Finset.mul_sum, h4]; ring
  have h7 : 0 ≤ ∑ i, ∑ j, w i j * (y i - y j) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by
      by_cases hij : i = j
      · subst hij; simp
      · exact mul_nonneg (mul_nonneg (hS i j hij) (Real.exp_pos _).le) (sq_nonneg _)
  linarith

end TNLean.PEPS.MarkovGenerator
