/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.ParentHamiltonian.QuasiLocalState.QuasiLocalCommutatorLocality
import TNLean.MPS.ParentHamiltonian.LocalExpectation.LocalParentExpectation
import TNLean.MPS.ParentHamiltonian.BlockGroundSpace.BlockSumIntervalSpaces

/-!
# Finite open-chain expectations from local zero energy

A nonwrapping finite-volume interaction sum is the sum of its ordinary
translated quasi-local interval observables. Consequently a linear
functional vanishing on every translate of a local interaction also
vanishes on every finite open-chain sum. Translation invariance,
positivity, normalization, and continuity of the functional are unnecessary.

This is the finite-volume zero-energy consequence used in the ground-state
face argument of Nachtergaele, arXiv:cond-mat/9410110, Theorem 1.1,
equation (3.12), and lines 1469--1482.
-/

open MPTensor

section

open MPSTensor
open scoped Matrix BigOperators

open ManyBody.Interaction (chainTranslates hamiltonian_chainTranslates_eq_sum_range)

namespace SpinChain

variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]

/-- The quasi-local image of a finite open sum is the sum of the nonwrapping
translated interaction observables. Source: Nachtergaele,
arXiv:cond-mat/9410110, equation (3.12). -/
theorem quasiLocalIntervalObservable_hamiltonian_chainTranslates (a : ℤ) {R : ℕ}
    (h : Matrix (Fin R → α) (Fin R → α) ℂ) (N : ℕ) :
    quasiLocalIntervalObservable α a N ((chainTranslates R N h).hamiltonian) =
      ∑ i ∈ Finset.range (N + 1 - R),
        quasiLocalIntervalObservable α (a + (i : ℤ)) R h := by
  rw [hamiltonian_chainTranslates_eq_sum_range, map_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi' : i + R ≤ N := by
    have hi'' := Finset.mem_range.mp hi
    omega
  simp only [dite_eq_left hi']
  exact quasiLocalIntervalObservable_placeAlong_chainWindow a N i h hi'

/-- Vanishing expectation on every local translate implies vanishing
expectation on every finite open interaction sum. The functional need only
be linear; in particular no translation invariance is imposed on a state.
Source: Nachtergaele, arXiv:cond-mat/9410110, equation (3.12) and the
zero-energy face in Theorem 1.1. -/
theorem apply_quasiLocalIntervalObservable_hamiltonian_chainTranslates_eq_zero
    (φ : QuasiLocalAlgebra α →ₗ[ℂ] ℂ) {R : ℕ}
    (h : Matrix (Fin R → α) (Fin R → α) ℂ)
    (hzero : ∀ a : ℤ, φ (quasiLocalIntervalObservable α a R h) = 0)
    (a : ℤ) (N : ℕ) :
    φ (quasiLocalIntervalObservable α a N ((chainTranslates R N h).hamiltonian)) = 0 := by
  simp only [quasiLocalIntervalObservable_hamiltonian_chainTranslates a h N,
    map_sum, hzero, Finset.sum_const_zero]

end SpinChain

end

section

open scoped Matrix ComplexOrder BigOperators
open SpinChain

open ManyBody.Interaction (chainTranslates)

namespace MPSTensor

variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]

end MPSTensor

end
