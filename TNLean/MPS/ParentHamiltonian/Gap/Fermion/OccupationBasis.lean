/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.ParentHamiltonian.Gap.Fermion.Quadratic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# A simultaneous occupation basis

Any invertible one-particle eigenbasis gives a common eigenbasis on the
full spin space for every number-preserving quadratic Hamiltonian diagonal
in those modes. The eigenvalues are the sums over all subsets, including
the empty subset. The characteristic polynomial accounts for all
multiplicities, even at degeneracies.

This proof from the canonical anticommutation relations does not require
normality or a choice of phases or ordering of the eigenvectors.
-/

@[expose] public section

noncomputable section

open Matrix Polynomial
open scoped BigOperators

namespace ManyBody.Fermion

variable {V : Type*} [Fintype V]

/-- Energy of an occupation pattern with one-particle energies `d`. -/
def energy (d : V → ℂ) (σ : V → Fin 2) : ℂ :=
  ∑ i, if σ i = 1 then d i else 0

omit [Fintype V] in
private theorem independent_occupations [Finite V] {ι : Type*} [Fintype ι]
    (x : (V → Fin 2) → ι → ℂ) (B : V → Matrix ι ι ℂ)
    (hx : ∀ σ, x σ ≠ 0)
    (he : ∀ i σ, B i *ᵥ x σ = if σ i = 1 then x σ else 0) :
    LinearIndependent ℂ x := by
  classical
  let := Fintype.ofFinite V
  rw [Fintype.linearIndependent_iff]
  intro c hc σ
  have hz (s : Finset V) :
      ∑ τ, (if ∀ i ∈ s, τ i = σ i then c τ • x τ else 0) = 0 := by
    induction s using Finset.induction_on with
    | empty => simpa using hc
    | @insert i s _ ih =>
      let R := if σ i = 1 then B i else 1 - B i
      have hr (τ : V → Fin 2) : R *ᵥ x τ = if τ i = σ i then x τ else 0 := by
        unfold R
        split
        · rename_i hi
          rw [he, hi]
        · rw [sub_mulVec, one_mulVec, he]
          split_ifs <;> first | omega | abel
      have h := congrArg (fun y ↦ R *ᵥ y) ih
      rw [mulVec_sum, mulVec_zero] at h
      refine Eq.trans (Finset.sum_congr rfl fun τ _ ↦ ?_) h
      simp only [Finset.forall_mem_insert]
      by_cases ht : ∀ j ∈ s, τ j = σ j
      · rw [ite_eq_left ht, mulVec_smul, hr]
        simp only [and_iff_left ht]
        split <;> simp
      · simp [ht]
  have h := hz Finset.univ
  simp only [Finset.mem_univ, forall_const, ← funext_iff, Finset.sum_ite_eq', ↓reduceIte] at h
  exact (smul_eq_zero.mp h).resolve_right (hx σ)

variable [LinearOrder V] {U B : Matrix V V ℂ}

private theorem dual_modes (h : B * U = 1) (i j : V) :
    destroy (B.row i) * create (U.col j) + create (U.col j) * destroy (B.row i) =
      if i = j then 1 else 0 := by
  rw [destroy_create_add, show B.row i ⬝ᵥ U.col j = (B * U) i j from rfl, h, Matrix.one_apply]
  split <;> simp

private theorem exists_occupied (h : B * U = 1) (s : Finset V) :
    ∃ x : (V → Fin 2) → ℂ, x ≠ 0 ∧
      (∀ i ∉ s, destroy (B.row i) *ᵥ x = 0) ∧ (∀ i ∈ s, create (U.col i) *ᵥ x = 0) := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨Pi.single (fun _ ↦ 0) 1, ?_, fun _ _ ↦ destroy_vacuum _, by simp⟩
    exact fun he ↦ (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congrFun he (fun _ ↦ 0))
  | @insert i s hi ih =>
    obtain ⟨x, hx, ha, hc⟩ := ih
    have hdual (j : V) := congrArg (fun A ↦ A *ᵥ x) (dual_modes h j i)
    refine ⟨create (U.col i) *ᵥ x, ?_, ?_, ?_⟩
    · intro hz
      have ht := hdual i
      rw [add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hz, ha i hi, mulVec_zero, mulVec_zero,
        add_zero, ite_eq_left rfl, one_mulVec] at ht
      exact hx ht.symm
    · intro j hj
      rw [Finset.mem_insert, not_or] at hj
      have ht := hdual j
      rw [add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ha j hj.2, mulVec_zero, add_zero,
        ite_eq_right hj.1, zero_mulVec] at ht
      exact ht
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · rw [mulVec_mulVec, create_mul_self, zero_mulVec]
      have ht := congrArg (fun A ↦ A *ᵥ x) (create_create_add (U.col j) (U.col i))
      rw [add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hc j hj, mulVec_zero, add_zero,
        zero_mulVec] at ht
      exact ht

/-- For each assignment of bits to the modes there is a nonzero vector
with exactly those occupation numbers. -/
theorem exists_occupation_vector (h : B * U = 1) (σ : V → Fin 2) :
    ∃ x : (V → Fin 2) → ℂ, x ≠ 0 ∧ ∀ i,
      (create (U.col i) * destroy (B.row i)) *ᵥ x = if σ i = 1 then x else 0 := by
  obtain ⟨x, hx, ha, hc⟩ := exists_occupied h (Finset.univ.filter fun i ↦ σ i = 1)
  refine ⟨x, hx, fun i ↦ ?_⟩
  split
  · rename_i hi
    have ht := congrArg (fun A ↦ A *ᵥ x) (dual_modes h i i)
    rw [add_mulVec, ← mulVec_mulVec, hc i (by simp [hi]), mulVec_zero, zero_add,
      ite_eq_left rfl, one_mulVec] at ht
    exact ht
  · rename_i hi
    rw [← mulVec_mulVec, ha i (by simp [hi]), mulVec_zero]

/-- The mode occupation vectors form an invertible simultaneous
diagonalization for *all* one-particle matrices with this basis. -/
theorem exists_occupation_basis (h : B * U = 1) :
    ∃ P : Matrix (V → Fin 2) (V → Fin 2) ℂ, IsUnit P ∧ ∀ d : V → ℂ,
      quadratic (U * diagonal d * B) * P = P * diagonal (energy d) := by
  choose x hx he using exists_occupation_vector h
  let P := Matrix.of fun σ τ ↦ x τ σ
  refine ⟨P, Matrix.linearIndependent_col_iff_isUnit.mp ?_, fun d ↦ ?_⟩
  · exact independent_occupations x (fun i ↦ create (U.col i) * destroy (B.row i)) hx
      (fun i σ ↦ he σ i)
  · have hm (τ) :
        quadratic (U * diagonal d * B) *ᵥ x τ = energy d τ • x τ := by
      rw [quadratic_mul_diagonal_mul, Matrix.sum_mulVec, energy, Finset.sum_smul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_mulVec, he]
      split <;> simp
    ext σ τ
    rw [mul_diagonal, mul_comm]
    exact congrFun (hm τ) σ

/-- The full characteristic polynomial is a product over all subsets of
the one-particle modes. Each subset contributes one factor, even when
different subsets have the same total energy. -/
theorem charpoly_quadratic_of_diagonalization (h : B * U = 1) (d : V → ℂ) :
    (quadratic (U * diagonal d * B)).charpoly =
      ∏ σ, (X - C (energy d σ)) := by
  obtain ⟨P, hP, he⟩ := exists_occupation_basis h
  rw [Matrix.charpoly_eq_of_mul_eq_mul ((Matrix.isUnit_iff_isUnit_det P).mp hP).ne_zero (he d),
    Matrix.charpoly_diagonal]

end ManyBody.Fermion
