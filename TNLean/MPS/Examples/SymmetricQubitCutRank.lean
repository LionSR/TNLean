/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.InformationTheory.Hamming
public import Mathlib.LinearAlgebra.Matrix.Rank
import TNLean.Algebra.FiniteHankelRank

/-!
# Cut rank of symmetric qubit tensors

A symmetric qubit tensor is specified by its amplitude at each Hamming weight.
After a cut its coefficient matrix is a pullback of a rectangular Hankel matrix.
A finite, nonzero contraction of order `k` bounds this rank by `k`, including
when the first or last contraction coefficient vanishes. The physical two-body
specialization permits every forbidden bra with nonzero symmetric part.

The symmetric components arise in Ji, Wei and Zeng, Phys. Rev. A 84, 042338
(2011), section on general homogeneous constraints.
-/

public section

namespace TNLean.SymmetricQubit

open TNLean.FiniteHankel
open scoped BigOperators

variable {K : Type*} [Field K]

/-- Coefficient matrix at a physical cut of a permutation-symmetric qubit tensor. -/
def symmetricCutMatrix (a b : ℕ) (s : ℕ → K) :
    Matrix (Fin a → Fin 2) (Fin b → Fin 2) K :=
  fun x y ↦ s (hammingNorm x + hammingNorm y)

private def weightIndex {n : ℕ} (x : Fin n → Fin 2) : Fin (n + 1) :=
  ⟨hammingNorm x, Nat.lt_succ_of_le (by simpa using hammingNorm_le_card_fintype (x := x))⟩

/-- Hamming-weight multiplicities at the physical sites do not increase cut rank. -/
theorem rank_symmetricCutMatrix_le_of_contraction {a b k : ℕ}
    (s : ℕ → K) (p : Fin (k + 1) → K) (hp : ∃ d, p d ≠ 0)
    (h : ∀ t, t + k ≤ a + b → ∑ d, p d * s (t + d.val) = 0) :
    (symmetricCutMatrix a b s).rank ≤ k := by
  have hr := (weightHankel a b s).rank_submatrix_le_of_finite_width (@weightIndex a)
    (@weightIndex b)
  exact hr.trans (rank_weightHankel_le_of_contraction s p hp h)

/-- Contraction of a two-site bra against the symmetric tensor, with the other
sites fixed in a computational-basis configuration. The entries of `f` are
bra coefficients. -/
def pairContraction {n : ℕ} (f : Matrix (Fin 2) (Fin 2) K) (s : ℕ → K)
    (x : Fin n → Fin 2) : K :=
  ∑ i, ∑ j, f i j * s (hammingNorm x + i.val + j.val)

private theorem exists_config_of_weight {n t : ℕ} (h : t ≤ n) :
    ∃ x : Fin n → Fin 2, hammingNorm x = t := by
  refine ⟨fun i ↦ if i.val < t then 1 else 0, ?_⟩
  simp [hammingNorm, Fin.card_filter_val_lt, Nat.min_eq_right h]

/-- A genuine physical two-site constraint with nonzero symmetric part bounds
the Schmidt rank of every symmetric qubit solution by two, across every cut.
The coefficients on the equal-spin configurations may both vanish. -/
theorem rank_symmetricCutMatrix_le_two_of_pairContraction {a b : ℕ}
    (s : ℕ → K) (f : Matrix (Fin 2) (Fin 2) K)
    (hf : f 0 0 ≠ 0 ∨ f 0 1 + f 1 0 ≠ 0 ∨ f 1 1 ≠ 0)
    (h : ∀ x : Fin (a + b - 2) → Fin 2, pairContraction f s x = 0) :
    (symmetricCutMatrix a b s).rank ≤ 2 := by
  let p : Fin 3 → K := ![f 0 0, f 0 1 + f 1 0, f 1 1]
  have hp : ∃ d, p d ≠ 0 := by
    rcases hf with ht | ht | ht
    · exact ⟨0, ht⟩
    · exact ⟨1, ht⟩
    · exact ⟨2, ht⟩
  apply rank_symmetricCutMatrix_le_of_contraction s p hp
  intro t ht
  obtain ⟨x, hx⟩ := exists_config_of_weight (show t ≤ a + b - 2 by omega)
  have he := h x
  simp [pairContraction, Fin.sum_univ_two, hx] at he
  simp [p, Fin.sum_univ_succ, add_mul]
  simpa only [add_assoc] using he

end TNLean.SymmetricQubit
