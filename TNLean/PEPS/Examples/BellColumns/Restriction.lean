/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Examples.BellColumns.Columns

/-!
# Removing the bottom rung

Separating height zero from all higher rungs leaves the free-end Hamiltonian
on the remaining board. Only the bottom pins, the guards at height zero and the
first hopping links enter the boundary contribution.
-/

@[expose] public section

open Finset Matrix

namespace BellColumns

variable {I : Type} {n : ℕ}

/-- Place a new bottom rung beneath the board in every column. -/
def stack (x : Board I n) (a : I → Spin) : Board I (n + 1) :=
  fun p ↦ Fin.cases (a p.1) (fun k ↦ x (p.1, k)) p.2

@[simp] theorem stack_zero (x : Board I n) (a : I → Spin) (i : I) :
    stack x a (i, 0) = a i := rfl

@[simp] theorem stack_succ (x : Board I n) (a : I → Spin) (i : I) (k : Fin (n + 1)) :
    stack x a (i, k.succ) = x (i, k) := rfl

/-- The basis on the two sides of the cut gives the full board basis. -/
def stackEquiv (I : Type) (n : ℕ) : Board I n × (I → Spin) ≃ Board I (n + 1) where
  toFun p := stack p.1 p.2
  invFun z := (fun p ↦ z (p.1, p.2.succ), fun i ↦ z (i, 0))
  left_inv _ := rfl
  right_inv z := by
    funext ⟨i, k⟩
    cases k using Fin.cases <;> rfl

@[simp] theorem stack_eq_stack {x y : Board I n} {a b : I → Spin} :
    stack x a = stack y b ↔ x = y ∧ a = b := by
  rw [← Prod.mk.injEq]
  exact (stackEquiv I n).apply_eq_iff_eq (x := (x, a)) (y := (y, b))

variable [DecidableEq I]

private theorem stack_comp_swap (y : Board I n) (b : I → Spin) (i : I)
    (k l : Fin (n + 1)) :
    stack y b ∘ Equiv.swap (i, k.succ) (i, l.succ) =
      stack (y ∘ Equiv.swap (i, k) (i, l)) b := by
  funext ⟨j, h⟩
  cases h using Fin.cases with
  | zero => simp [Equiv.swap_apply_def, (Fin.succ_ne_zero k).symm, (Fin.succ_ne_zero l).symm]
  | succ h =>
    simp only [Function.comp_apply, stack_succ, Equiv.swap_apply_def, Prod.mk.injEq, Fin.succ_inj]
    split_ifs <;> rfl

variable [Fintype I]

private theorem link_stack (x y : Board I n) (a b : I → Spin) (i : I) (k : Fin n) :
    link i k.succ (stack x a) (stack y b) = if a = b then link i k x y else 0 := by
  unfold link
  rw [Fin.castSucc_succ, hop_apply, hop_apply, stack_comp_swap]
  by_cases h : a = b <;> simp [h]

/-- Exactly the terms involving the bottom rung. -/
noncomputable def boundary (I : Type) [Fintype I] [DecidableEq I] (n : ℕ) :
    Matrix (Board I (n + 1)) (Board I (n + 1)) ℂ :=
  ∑ i, (pinTerm i + guardTerm (i, 0) + link i (0 : Fin (n + 1)))

/-- After removing the terms involving the bottom rung the remaining matrix is
the free-end Hamiltonian tensored with the identity on the bottom rungs. -/
theorem pinned_stack (x y : Board I n) (a b : I → Spin) :
    pinned I (n + 1) (stack x a) (stack y b) =
      (if a = b then bulk I n x y else 0) + boundary I n (stack x a) (stack y b) := by
  have hg (i : I) (k : Fin (n + 1)) :
      guardTerm (i, k.succ) (stack x a) (stack y b) =
        if a = b then guardTerm (i, k) x y else 0 := by
    by_cases h : a = b <;> simp [guardTerm, diagonal_apply, h]
    rfl
  simp only [pinned, bulk, boundary, Matrix.add_apply, Matrix.sum_apply, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_succ (n := n + 1), Fin.sum_univ_succ (n := n), hg,
    link_stack, sum_add_distrib]
  by_cases h : a = b <;> simp [h] <;> abel

end BellColumns
