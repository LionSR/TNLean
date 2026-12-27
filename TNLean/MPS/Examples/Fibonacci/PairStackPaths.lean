/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.Fibonacci.FibonacciGSymbol
public import Mathlib.Data.Nat.Fib.Basic

/-!
# Paths of bonds in a stack of Fibonacci tensors on pairs

The three virtual indices of the τ tensor are the edges (0,1), (1,0), (1,1).
A stack of `n + 1` tensors has a compatible row precisely when the edges
form a path. There are `F_{n+4}` such paths. Bond indices are kept in the
order of `MPOTensor.stackedTensor`.

We use the F-symbol gauge of `fibStringNetTensor_conj`.

## References

* Bultinck et al., arXiv:1511.08090, Appendix D.1.1, for the single-layer labels.
-/

@[expose] public section

noncomputable section

open scoped Matrix Kronecker
open MPOTensor GoldenInt

namespace FibonacciCompression.PairStack

/-- The bond of a positive stack, indexed by the number of layers after the first. -/
abbrev Bond (n : ℕ) := Fin (3 ^ (n + 1))

/-- Separate the last layer, with exactly the index convention of `mulTensor`. -/
def split (n : ℕ) : Bond (n + 1) ≃ Bond n × Fin 3 := finProdFinEquiv.symm

/-- Upper plaquette of the first layer. -/
def top : (n : ℕ) → Bond n → Fin 2
  | 0, p => (fibLetter p).1
  | n + 1, p => top n (split n p).1

/-- Lower plaquette of the last layer. -/
def bottom : (n : ℕ) → Bond n → Fin 2
  | 0, p => (fibLetter p).2
  | n + 1, p => (fibLetter (split n p).2).2

/-- Every pair of neighbouring layers agrees at the shared plaquette. -/
def compatible : (n : ℕ) → Bond n → Bool
  | 0, _ => true
  | n + 1, p => compatible n (split n p).1 &&
      (bottom n (split n p).1 == (fibLetter (split n p).2).1)

/-- The rows which survive the sum over the intermediate physical indices. -/
abbrev Path (n : ℕ) := {p : Bond n // compatible n p = true}

private def endings (n : ℕ) (b : Fin 2) : ℕ :=
  ∑ p : Bond n, if compatible n p = true ∧ bottom n p = b then 1 else 0

private theorem endings_succ_zero (n : ℕ) : endings (n + 1) 0 = endings n 1 := by
  unfold endings
  rw [← (split n).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Fin.sum_univ_three]
  simp [compatible, bottom, fibLetter]
  rfl

private theorem endings_succ_one (n : ℕ) :
    endings (n + 1) 1 = endings n 0 + endings n 1 := by
  unfold endings
  rw [← (split n).symm.sum_comp, Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Fin.sum_univ_three]
  simp [compatible, bottom, fibLetter]
  rfl

private theorem endings_fib (n : ℕ) :
    endings n 0 = Nat.fib (n + 2) ∧ endings n 1 = Nat.fib (n + 3) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [endings_succ_zero, endings_succ_one, ih.1, ih.2]
    exact ⟨rfl, (Nat.fib_add_two (n := n + 2)).symm⟩

/-- With one or more layers, the path dimensions are 3, 5, 8, 13, … . -/
theorem card_path (n : ℕ) : Fintype.card (Path n) = Nat.fib (n + 4) := by
  rw [show Nat.fib (n + 4) = endings n 0 + endings n 1 by
    rw [(endings_fib n).1, (endings_fib n).2]
    exact Nat.fib_add_two (n := n + 2)]
  unfold Path endings
  rw [Fintype.card_subtype, ← Finset.sum_add_distrib, Finset.card_eq_sum_ones,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  generalize bottom n p = b
  fin_cases b <;> simp

end FibonacciCompression.PairStack
